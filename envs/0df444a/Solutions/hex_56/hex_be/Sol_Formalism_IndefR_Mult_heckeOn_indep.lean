-- Prove2me | solution 1 for Formalism.IndefR.Mult.heckeOn_indep
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:36:25.2574+00:00
-- url     : https://prove2.me/submissions/1231ce0d-f163-4747-a372-963fe7f3002d

import Definitions.hex_7a.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_MultLemmas
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar

section
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
variable {S : D.what₂.Tau → SPar}

theorem aux_rd (τ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ) (c : ℂ) (φ : GA D V → ℂ) :
    Rder θ V τ X (c • φ) = c • Rder θ V τ X φ := by
  funext g
  show deriv (fun t : ℝ => c * φ (g * oneP θ V τ X t)) 0 = c * deriv (fun t : ℝ => φ (g * oneP θ V τ X t)) 0
  exact deriv_const_mul_field c

theorem aux_rdc (τ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ) (c : ℂ) (φ : GA D V → ℂ) :
    RderC θ V τ X (c • φ) = c • RderC θ V τ X φ := by
  unfold Formalism.L2.Theta.RderC
  funext g
  simp only [aux_rd, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem aux_foldR (c : ℂ) (l : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ)) (φ : GA D V → ℂ) :
    l.foldr (fun p f => Rder θ V p.1 p.2 f) (c • φ) = c • l.foldr (fun p f => Rder θ V p.1 p.2 f) φ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [ih, aux_rd]

theorem aux_gelf (τ : D.what₂.Tau) (k : ℕ) (c : ℂ) (φ : GA D V → ℂ) :
    gelf θ V τ k (c • φ) = c • gelf θ V τ k φ := by
  unfold Formalism.L2.Theta.gelf
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have key : ∀ (L : List ((GA D V → ℂ) → (GA D V → ℂ))), (∀ f ∈ L, ∀ ψ, f (c • ψ) = c • f ψ) →
      L.foldr (fun f acc => f acc) (c • φ) = c • L.foldr (fun f acc => f acc) φ := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a L ih =>
      intro hL
      rw [List.foldr_cons, List.foldr_cons, ih (fun f hf => hL f (List.mem_cons_of_mem _ hf)),
        hL a (List.mem_cons_self)]
  refine key _ fun f hf ψ => ?_
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hf
  exact aux_rdc θ V τ _ c ψ

theorem aux_sm {φ : GA D V → ℂ} (h : IsAutFunSm θ V φ) (c : ℂ) : IsAutFunSm θ V (c • φ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro γ hγ g
    show c * φ (γ * g) = c * φ g
    rw [h.left γ hγ g]
  · obtain ⟨U, hU, h1⟩ := h.level
    refine ⟨U, hU, fun k hk hk' g => ?_⟩
    show c * φ (g * k) = c * φ g
    rw [h1 k hk hk' g]
  · exact h.cont.const_smul c
  · intro k τs Xs hX g
    exact (h.smooth k τs Xs hX g).const_smul c
  · obtain ⟨W, hW, hm, hg⟩ := h.zfin
    exact ⟨W, hW, W.smul_mem c hm, hg⟩
  · obtain ⟨N, hN⟩ := h.growth
    refine ⟨N, fun l hl x => ?_⟩
    obtain ⟨C, hC⟩ := hN l hl x
    refine ⟨‖c‖ * C, fun g hg => ?_⟩
    rw [aux_foldR]
    show ‖c * _‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC g hg) (norm_nonneg _)

theorem aux_zero : IsAutFunSm θ V (0 : GA D V → ℂ) := by
  refine ⟨⟨fun _ _ _ => rfl, ⟨⊤, isOpen_univ, fun _ _ _ _ => rfl⟩, continuous_const⟩, ?_, ?_, ?_⟩
  · intro k τs Xs _ g
    exact contDiff_const
  · refine ⟨⊥, inferInstance, Submodule.zero_mem _, fun τ k f hf => ?_⟩
    rw [Submodule.mem_bot] at hf ⊢
    have := aux_gelf θ V τ k 0 (0 : GA D V → ℂ)
    rw [zero_smul, zero_smul] at this
    rw [hf]; exact this
  · refine ⟨0, fun l _ x => ⟨0, fun g _ => ?_⟩⟩
    have := aux_foldR θ V 0 l (0 : GA D V → ℂ)
    rw [zero_smul, zero_smul] at this
    rw [this]
    simp
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
variable {V} {S : D.what₂.Tau → SPar}
theorem _root_.solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (K : Set (GA D V))
    (x : GA D V) (R R' : Finset (GA D V)) (T : MMap M)
    (hinv : ∀ a ∈ K, a⁻¹ ∈ K)
    (hT : ∀ v, ∀ k ∈ K, ∀ g, T v (g * k) = T v g) (hR : IsCosetRep V K x R) (hR' : IsCosetRep V K x R') :
    heckeOn M R T = heckeOn M R' T  := by
  refine MultilinearMap.ext fun v => funext fun g => ?_
  show (∑ γ ∈ R, T v (g * γ)) = ∑ γ ∈ R', T v (g * γ)
  have ex : ∀ (R1 R2 : Finset (GA D V)), IsCosetRep V K x R1 → IsCosetRep V K x R2 → ∀ γ ∈ R1, ∃! γ', γ' ∈ R2 ∧ γ'⁻¹ * γ ∈ K := by
    intro R1 R2 h1 h2 γ hγ
    exact h2.2 γ (h1.1 γ hγ).2
  have val : ∀ γ γ' : GA D V, γ'⁻¹ * γ ∈ K → T v (g * γ) = T v (g * γ') := by
    intro γ γ' h
    have := hT v _ h (g * γ')
    rwa [mul_assoc, mul_inv_cancel_left] at this
  refine Finset.sum_bij (fun γ hγ => (ex R R' hR hR' γ hγ).choose) ?_ ?_ ?_ ?_
  · intro γ hγ
    exact (ex R R' hR hR' γ hγ).choose_spec.1.1
  · intro a ha b hb e
    have sa := (ex R R' hR hR' a ha).choose_spec.1
    have sb := (ex R R' hR hR' b hb).choose_spec.1
    rw [← e] at sb
    set c := (ex R R' hR hR' a ha).choose with hc
    have U := ex R' R hR' hR c sa.1
    have inv : ∀ y : GA D V, c⁻¹ * y ∈ K → y⁻¹ * c ∈ K := by
      intro y hy
      have := hinv _ hy
      rwa [_root_.mul_inv_rev, inv_inv] at this
    exact U.unique ⟨ha, inv a sa.2⟩ ⟨hb, inv b sb.2⟩
  · intro d hd
    obtain ⟨γ, ⟨hγ, hk⟩, _⟩ := ex R' R hR' hR d hd
    refine ⟨γ, hγ, ?_⟩
    have s := (ex R R' hR hR' γ hγ).choose_spec
    refine (s.2 d ⟨hd, ?_⟩).symm
    have := hinv _ hk
    rwa [_root_.mul_inv_rev, inv_inv] at this
  · intro a ha
    exact val a _ (ex R R' hR hR' a ha).choose_spec.1.2


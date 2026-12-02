-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln17_PCutBoundRep___InFP_66d167b68051
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:36:29.672255+00:00
-- url     : https://prove2.me/submissions/4f2a8d5c-7743-4851-a656-532009645dc9

import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_e5.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InFPOfMul
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.FrobeniusPowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17 Formalism.MainNotions.N.Ln17.PCutBoundRep
variable (W : LocWach PD LL O v n) {T : LocLat G Qp LL O}
theorem _root_.solution (hT : IsCrys PD T.ρ) (hP2 : Formalism.MainNotions.DeltaInvariantLattices.P2W W) {c : ZMod n} {e : ℕ} {f : LetA O n}
    {x : W.DD T} (h : InFP W T c e f x) : InFP W T c e (W.γA W.gam f) (W.γ T x)  := by
  have hsm : ∀ (g : W.Gam) (a : LetA O n) (y : W.DD T), W.γD T g (a • y) = letγ (n := n) (W.γ₀ g) a • W.γD T g y := by
    intro g a y
    rw [← algebraMap_smul W.EE a y, W.γD_smul, W.γE_ext, algebraMap_smul]
  have hl : ∀ (g : W.Gam) (i : ZMod n), letγ (n := n) (W.γ₀ g) (letE (O := O) i) = letE i := by
    intro g i
    funext j
    simp [letγ, letE, Pi.single_apply]
  have hΔ : ∀ (g : W.Gam) (x : W.DD T), x ∈ W.NΔ T → W.γD T g x ∈ W.NΔ T := by
    intro g x hx
    refine ⟨W.N_Γ T g x hx.1, fun δ hδ => ?_⟩
    rw [← W.γD_mul, mul_comm, W.γD_mul, hx.2 δ hδ]
  have hNl : ∀ (g : W.Gam) (i : ZMod n) (x : W.DD T), x ∈ W.Nl T i → W.γD T g x ∈ W.Nl T i := by
    intro g i x hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨W.γD T g y, W.N_Γ T g y hy, ?_⟩
    show (letE (O := O) i : LetA O n) • (W.γD T g y) = W.γD T g ((letE (O := O) i : LetA O n) • y)
    rw [hsm, hl]
  have hA : ∀ (g : W.Gam) (a : LetA O n), a ∈ W.AΔ → W.γA g a ∈ W.AΔ := by
    intro g a ha δ hδ
    have hc : W.γ₀ δ * W.γ₀ g = W.γ₀ g * W.γ₀ δ := by rw [← map_mul, ← map_mul, mul_comm]
    have hcomm : W.γA δ (W.γA g a) = W.γA g (W.γA δ a) := by
      funext i
      have := congrArg (fun f : PowerSeries O →ₐ[O] PowerSeries O => f (a i)) hc
      simpa [LocWach.γA, letγ] using this
    rw [hcomm, ha δ hδ]
  have hφγ : ∀ (g : W.Gam) (e : ℕ) (x : W.DD T), W.γD T g (((W.φD T) ^ e) x) = ((W.φD T) ^ e) (W.γD T g x) := by
    intro g e
    induction e with
    | zero => intro x; simp
    | succ e ih =>
      intro x
      have h4 : ∀ y : W.DD T, ((W.φD T) ^ (e + 1)) y = (W.φD T) (((W.φD T) ^ e) y) := by
        intro y; rw [pow_succ']; rfl
      rw [h4, h4, ← ih, ← W.φγ_comm]
  have hPp : ∀ (g : W.Gam) (c : ZMod n) (e : ℕ) (y : W.DD T), y ∈ Pp W T c e → W.γD T g y ∈ Pp W T c e := by
    intro g c e y hy
    refine AddSubgroup.closure_induction (p := fun y _ => W.γD T g y ∈ Pp W T c e) ?_ ?_ ?_ ?_ hy
    · rintro z ⟨a, ha, x, hx, rfl⟩
      rw [hsm, hφγ]
      exact AddSubgroup.subset_closure ⟨W.γA g a, hA g a ha, W.γD T g x, ⟨hΔ g x hx.1, hNl g c x hx.2⟩, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro x _ hx
      rw [map_neg]
      exact neg_mem hx
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨W.γD T W.gam y, hPp W.gam c e y hy, by
    show W.γD T W.gam (f • y) = W.γA W.gam f • W.γD T W.gam y
    rw [hsm]; rfl⟩




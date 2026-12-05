-- Prove2me | solution 1 for GlobalTheory.SelfDualFirstProj.exists_pair_of_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:22:22.406713+00:00
-- url     : https://prove2.me/submissions/b300c270-4d45-404e-9c84-2ef026022c7a

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftPRouteSmall
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_37.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeAtFinitePlaceEqIntegralSpanGenerato
import Definitions.hex_af.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DivisiblePontryaginAnnihilatorDuality
import Definitions.hex_b0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalSubgroupFirstProjEqAnnihilator
import Theorems.hex_c3.hex_49.Thm_GlobalTheory_DualTransfer_mem_of_double_annihilator
import Theorems.hex_42.hex_bc.Thm_GlobalTheory_SelfDualFirstProj_exists_finite_residues_pi
import Theorems.hex_36.hex_34.Thm_GlobalTheory_SelfDualFirstProj_exists_nat_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open ValuativeRel
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.SelfDualFirstProj
variable {F : Type} [Field F] [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
theorem solution : ∀ {F : Type} [Field F] [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {κ : Type} [Fintype κ]
    [DecidableEq κ] (ψk : AddChar (Fv F v) ℂ) (Λ : AddSubgroup ((κ → Fv F v) × (κ → Fv F v))) (c : Fv F v), c ≠ 0 →
    (∀ x : Fv F v, (∀ y ∈ v.adicCompletionIntegers F, ψk (x * y) = 1) ↔ x ∈ v.adicCompletionIntegers F) →
    (∀ w, w ∈ Λ ↔ ∀ l ∈ Λ, ψk (w.1 ⬝ᵥ l.2 - l.1 ⬝ᵥ w.2) = 1) →
    (∀ l ∈ Λ, ∀ i, c * l.1 i ∈ v.adicCompletionIntegers F ∧ c * l.2 i ∈ v.adicCompletionIntegers F) →
    ∀ η : κ → Fv F v, (∀ b : κ → Fv F v, ((0 : κ → Fv F v), b) ∈ Λ → ψk (η ⬝ᵥ b) = 1) → ∃ y, (η, y) ∈ Λ := by
  intro F _ _ v κ _ _ ψk Λ c hc hψ hself hbd η hη
  let O := v.adicCompletionIntegers F
  have ψ1 : ∀ x : Fv F v, x ∈ O → ψk x = 1 := fun x hx => by
    simpa using (hψ x).2 hx 1 O.one_mem
  have dotO : ∀ u w : κ → Fv F v, (∀ i, u i ∈ O) → (∀ i, w i ∈ O) → u ⬝ᵥ w ∈ O := by
    intro u w hu hw
    exact O.toSubring.sum_mem fun i _ => O.toSubring.mul_mem (hu i) (hw i)
  let L₀ : AddSubgroup (κ → Fv F v) := AddSubgroup.pi Set.univ (fun _ => O.toSubring.toAddSubgroup)
  have hL₀ : ∀ x, x ∈ L₀ ↔ ∀ i, x i ∈ O := fun x => by
    simp [L₀, AddSubgroup.mem_pi]
  let P : AddSubgroup (κ → Fv F v) := Λ.map (AddMonoidHom.fst _ _)
  have hP : ∀ x, x ∈ P ↔ ∃ y, (x, y) ∈ Λ := fun x => by
    simp only [P, AddSubgroup.mem_map, AddMonoidHom.coe_fst]
    constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨l.2, hl⟩
    · rintro ⟨y, hy⟩; exact ⟨(x, y), hy, rfl⟩

  have LB : ∀ u₁ u₂ : κ → Fv F v, (∀ i, u₁ i ∈ O) → (∀ i, u₂ i ∈ O) → (c • u₁, c • u₂) ∈ Λ := by
    intro u₁ u₂ h₁ h₂
    refine (hself _).2 fun l hl => ψ1 _ ?_
    have e1 : (c • u₁) ⬝ᵥ l.2 = u₁ ⬝ᵥ (c • l.2) := by rw [smul_dotProduct, dotProduct_smul]
    have e2 : l.1 ⬝ᵥ (c • u₂) = (c • l.1) ⬝ᵥ u₂ := by rw [smul_dotProduct, dotProduct_smul]
    simp only
    rw [e1, e2]
    exact O.toSubring.sub_mem (dotO _ _ h₁ fun i => (hbd l hl i).2) (dotO _ _ (fun i => (hbd l hl i).1) h₂)
  have hsingle : ∀ i (t : Fv F v), t ∈ O → ∀ j, (Pi.single i t : κ → Fv F v) j ∈ O := by
    intro i t ht j
    by_cases h : j = i
    · subst h; simpa using ht
    · simp [Pi.single_apply, h, O.zero_mem]

  have hcη : ∀ i, c * η i ∈ O := by
    intro i
    refine (hψ _).1 fun t ht => ?_
    have hb : ((0 : κ → Fv F v), c • Pi.single i t) ∈ Λ := by
      have := LB 0 (Pi.single i t) (fun _ => O.zero_mem) (hsingle i t ht)
      simpa using this
    have := hη _ hb
    rwa [dotProduct_smul, dotProduct_single, smul_eq_mul, ← mul_assoc] at this
  obtain ⟨N, hN, hNc⟩ := GlobalTheory.SelfDualFirstProj.exists_nat_mem v c hc
  have hNeq : ∀ z : Fv F v, (N : Fv F v) * z = (c⁻¹ * N) * (c * z) := fun z => by
    field_simp
  have bich : GlobalTheory.PlaceModel.IsBichar (fun x y : κ → Fv F v => ψk (x ⬝ᵥ y)) :=
    ⟨fun a b y => by simp only [add_dotProduct, AddChar.map_add_eq_mul],
     fun a y z => by simp only [dotProduct_add, AddChar.map_add_eq_mul],
     fun y => by simp, fun a => by simp⟩
  have hmem : η ∈ P := by
    refine GlobalTheory.DualTransfer.mem_of_double_annihilator (fun x y => ψk (x ⬝ᵥ y)) bich ⊤ ⊤ L₀ L₀ P
      le_top le_top le_top ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ N hN ?_ ?_ η trivial ?_ ?_
    · intro u hu y hy
      exact ψ1 _ (dotO _ _ ((hL₀ u).1 hu) ((hL₀ y).1 hy))
    · intro x _ h
      refine (hL₀ x).2 fun i => (hψ _).1 fun t ht => ?_
      have := h (Pi.single i t) ((hL₀ _).2 (hsingle i t ht))
      rwa [dotProduct_single] at this
    · intro y _ h
      refine (hL₀ y).2 fun i => (hψ _).1 fun t ht => ?_
      have := h (Pi.single i t) ((hL₀ _).2 (hsingle i t ht))
      rwa [single_dotProduct, mul_comm] at this
    · intro k hk x _
      refine ⟨((k : Fv F v)⁻¹) • x, trivial, ?_⟩
      have hk0 : (k : Fv F v) ≠ 0 := by exact_mod_cast hk.ne'
      rw [← Nat.cast_smul_eq_nsmul (Fv F v), smul_smul, mul_inv_cancel₀ hk0, one_smul]
    · intro k hk x _
      refine ⟨((k : Fv F v)⁻¹) • x, trivial, ?_⟩
      have hk0 : (k : Fv F v) ≠ 0 := by exact_mod_cast hk.ne'
      rw [← Nat.cast_smul_eq_nsmul (Fv F v), smul_smul, mul_inv_cancel₀ hk0, one_smul]
    · intro k hk t t' h
      have hk0 : (k : Fv F v) ≠ 0 := by exact_mod_cast hk.ne'
      funext i
      have := congrFun h i
      simp only [Pi.smul_apply, nsmul_eq_mul] at this
      exact mul_left_cancel₀ hk0 this
    · intro k hk
      obtain ⟨R, hR, h⟩ := GlobalTheory.SelfDualFirstProj.exists_finite_residues_pi (κ := κ) v k hk
      exact ⟨R, hR, fun t ht => by
        obtain ⟨r, hr, u, hu, e⟩ := h t ((hL₀ t).1 ht)
        exact ⟨r, hr, u, (hL₀ u).2 hu, e⟩⟩
    · intro k hk
      obtain ⟨R, hR, h⟩ := GlobalTheory.SelfDualFirstProj.exists_finite_residues_pi (κ := κ) v k hk
      exact ⟨R, hR, fun t ht => by
        obtain ⟨r, hr, u, hu, e⟩ := h t ((hL₀ t).1 ht)
        exact ⟨r, hr, u, (hL₀ u).2 hu, e⟩⟩
    · intro u hu
      have hu' := (hL₀ u).1 hu
      refine (hP _).2 ⟨c • (0 : κ → Fv F v), ?_⟩
      have := LB ((c⁻¹ * N) • u) 0 (fun i => O.toSubring.mul_mem hNc (hu' i)) (fun _ => O.zero_mem)
      convert this using 2
      funext i
      simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
      field_simp
    · intro u hu
      obtain ⟨y, hy⟩ := (hP u).1 hu
      refine (hL₀ _).2 fun i => ?_
      simp only [Pi.smul_apply, nsmul_eq_mul]
      rw [hNeq]
      exact O.toSubring.mul_mem hNc (hbd _ hy i).1
    · refine (hL₀ _).2 fun i => ?_
      simp only [Pi.smul_apply, nsmul_eq_mul]
      rw [hNeq]
      exact O.toSubring.mul_mem hNc (hcη i)
    · intro y _ h
      refine hη y ((hself _).2 fun l hl => ?_)
      simp only [zero_dotProduct, zero_sub, AddChar.map_neg_eq_inv]
      rw [h l.1 ((hP _).2 ⟨l.2, hl⟩), inv_one]
  obtain ⟨y, hy⟩ := (hP η).1 hmem
  exact ⟨y, hy⟩

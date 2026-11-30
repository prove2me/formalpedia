-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_vanish_new_ab0c0847d5e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:27.094873+00:00
-- url     : https://prove2.me/submissions/0ac531ab-0131-4e18-a4fc-515936e9b3e6

import Mathlib
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_51.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockOldPartSurj
import Theorems.hex_dd.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_mConeMap_homog_27ff0e4cdb4a
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
theorem _root_.solution {N : ℕ} (y : (Σ k, ι k) → Ω) (v : Fin N → Ω) (E : K → ℕ) (ρ : Ω) (G : Fin N → MRing ι)
    (hG : ∀ j, IsMultiHomog (G j) E) (hGy : ∀ j, aeval y (G j) = v j * ρ)
    {x : (Σ k, ι k) → ℂ} (hx : x ∈ mcPts (mCoordIdeal y)) {f : MRing (addIdx ι N)}
    (hf : f ∈ mCoordIdeal (addBlock y v)) :
    eval (addBlock x fun j => eval x (map (Int.castRingHom ℂ) (G j))) (map (Int.castRingHom ℂ) f) = 0 := by
  classical

  let Γ : MRing (addIdx ι N) →ₐ[ℤ] MvPolynomial (Option K) (MRing ι) :=
    aeval fun p => MvPolynomial.C (substForms G p) * MvPolynomial.X p.1

  let Θ : MvPolynomial (Option K) Ω →+* MvPolynomial (Option K) (MvPolynomial K Ω) :=
    eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) fun o => Option.elim o
      (MvPolynomial.C (MvPolynomial.C ρ * ∏ k, (MvPolynomial.X k : MvPolynomial K Ω) ^ E k) * MvPolynomial.X none)
      fun k => MvPolynomial.C (MvPolynomial.X k) * MvPolynomial.X (some k)
  have hcomm : (MvPolynomial.map (mConeMap y).toRingHom).comp Γ.toRingHom =
      Θ.comp (mConeMap (addBlock y v)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun p => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int
        (((MvPolynomial.map (mConeMap y).toRingHom).comp Γ.toRingHom).comp C)
        ((Θ.comp (mConeMap (addBlock y v)).toRingHom).comp C)) r
    · obtain ⟨o, i⟩ := p
      cases o with
      | none =>
        change Fin N at i
        have hΓ : Γ (X ⟨none, i⟩) = MvPolynomial.C (G i) * MvPolynomial.X none := by
          simp only [Γ, aeval_X]
          rfl
        have hM : mConeMap (addBlock y v) (X ⟨none, i⟩) = MvPolynomial.C (v i) * MvPolynomial.X none := by
          simp only [mConeMap, aeval_X]
          rfl
        show MvPolynomial.map (mConeMap y).toRingHom (Γ (X ⟨none, i⟩)) = Θ (mConeMap (addBlock y v) (X ⟨none, i⟩))
        rw [hΓ, hM, map_mul, map_C, map_X, map_mul]
        have hC : ∀ w : Ω, Θ (MvPolynomial.C w) = MvPolynomial.C (MvPolynomial.C w) := fun w => eval₂Hom_C _ _ _
        have hX : Θ (MvPolynomial.X none) = MvPolynomial.C (MvPolynomial.C ρ *
            ∏ k, (MvPolynomial.X k : MvPolynomial K Ω) ^ E k) * MvPolynomial.X none := eval₂Hom_X' _ _ _
        rw [hC, hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, mConeMap_homog y (hG i), hGy i]
        simp only [map_mul]
        ring
      | some k =>
        have hΓ : Γ (X ⟨some k, i⟩) = MvPolynomial.C (X ⟨k, i⟩) * MvPolynomial.X (some k) := by
          simp only [Γ, aeval_X]
          rfl
        have hM : mConeMap (addBlock y v) (X ⟨some k, i⟩) = MvPolynomial.C (y ⟨k, i⟩) * MvPolynomial.X (some k) := by
          simp only [mConeMap, aeval_X]
          rfl
        show MvPolynomial.map (mConeMap y).toRingHom (Γ (X ⟨some k, i⟩)) =
          Θ (mConeMap (addBlock y v) (X ⟨some k, i⟩))
        rw [hΓ, hM, map_mul, map_C, map_X, map_mul]
        have hC : Θ (MvPolynomial.C (y ⟨k, i⟩)) = MvPolynomial.C (MvPolynomial.C (y ⟨k, i⟩)) := eval₂Hom_C _ _ _
        have hX : Θ (MvPolynomial.X (some k)) = MvPolynomial.C (MvPolynomial.X k) * MvPolynomial.X (some k) :=
          eval₂Hom_X' _ _ _
        have hY : (mConeMap y).toRingHom (X ⟨k, i⟩) = MvPolynomial.C (y ⟨k, i⟩) * MvPolynomial.X k := by
          simp [mConeMap]
        rw [hC, hX, hY, C_mul]
        ring
  have hzero : MvPolynomial.map (mConeMap y).toRingHom (Γ f) = 0 := by
    have h1 : MvPolynomial.map (mConeMap y).toRingHom (Γ f) = Θ (mConeMap (addBlock y v) f) :=
      RingHom.congr_fun hcomm f
    have h2 : mConeMap (addBlock y v) f = 0 := RingHom.mem_ker.mp hf
    rw [h1, h2, map_zero]

  let ψ : MRing ι →+* ℂ := (eval x).comp (MvPolynomial.map (Int.castRingHom ℂ))
  have hcoef : MvPolynomial.map ψ (Γ f) = 0 := by
    ext μ
    rw [coeff_map, coeff_zero]
    have hm : coeff μ (Γ f) ∈ mCoordIdeal y := by
      show _ ∈ RingHom.ker (mConeMap y)
      rw [RingHom.mem_ker]
      have := congrArg (coeff μ) hzero
      rwa [coeff_map, coeff_zero] at this
    exact hx.2 _ hm

  have hval : ((eval fun _ => (1 : ℂ)).comp ((MvPolynomial.map ψ).comp Γ.toRingHom)) =
      (eval (addBlock x fun j => eval x (map (Int.castRingHom ℂ) (G j)))).comp
        (MvPolynomial.map (Int.castRingHom ℂ)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun p => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int
        (((eval fun _ => (1 : ℂ)).comp ((MvPolynomial.map ψ).comp Γ.toRingHom)).comp C)
        (((eval (addBlock x fun j => eval x (map (Int.castRingHom ℂ) (G j)))).comp
          (MvPolynomial.map (Int.castRingHom ℂ))).comp C)) r
    · obtain ⟨o, i⟩ := p
      cases o with
      | none =>
        change Fin N at i
        have hΓ : Γ (X ⟨none, i⟩) = MvPolynomial.C (G i) * MvPolynomial.X none := by
          simp only [Γ, aeval_X]
          rfl
        show eval (fun _ => (1 : ℂ)) (MvPolynomial.map ψ (Γ (X ⟨none, i⟩))) =
          eval (addBlock x fun j => eval x (map (Int.castRingHom ℂ) (G j))) (map (Int.castRingHom ℂ) (X ⟨none, i⟩))
        rw [hΓ, map_mul, map_C, map_X, map_X, eval_X, map_mul, eval_C, eval_X, mul_one]
        rfl
      | some k =>
        have hΓ : Γ (X ⟨some k, i⟩) = MvPolynomial.C (X ⟨k, i⟩) * MvPolynomial.X (some k) := by
          simp only [Γ, aeval_X]
          rfl
        show eval (fun _ => (1 : ℂ)) (MvPolynomial.map ψ (Γ (X ⟨some k, i⟩))) =
          eval (addBlock x fun j => eval x (map (Int.castRingHom ℂ) (G j))) (map (Int.castRingHom ℂ) (X ⟨some k, i⟩))
        rw [hΓ, map_mul, map_C, map_X, map_X, eval_X, map_mul, eval_C, eval_X, mul_one]
        simp [ψ]
        rfl
  have h3 : eval (fun _ => (1 : ℂ)) (MvPolynomial.map ψ (Γ f)) =
      eval (addBlock x fun j => eval x (map (Int.castRingHom ℂ) (G j))) (map (Int.castRingHom ℂ) f) :=
    RingHom.congr_fun hval f
  rw [← h3, hcoef, map_zero]
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj

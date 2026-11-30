-- Prove2me | solution 1 for GlobalTheory.levelBasis_eq_of_isThetaPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:08:22.677601+00:00
-- url     : https://prove2.me/submissions/fcd7791e-b4d9-4a35-a3a0-a377b8263700

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_26.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroHalfStandardAltFormConstOfExponentOn
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPt
import Theorems.hex_44.hex_2e.Thm_GlobalTheory_TwoLevels_eq_of_proportional
import Theorems.hex_bf.hex_6f.Thm_GlobalTheory_TwoLevels_value_eq_mul
import Theorems.hex_24.hex_28.Thm_GlobalTheory_TwoLevels_levelPoint_injective
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_79.hex_5d.Thm_GlobalTheory_ThetaCoord_char_ext
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_ThetaCoord_lab_add
import Theorems.hex_4e.hex_3e.Thm_GlobalTheory_ThetaCoord_lab_nsmul
import Theorems.hex_cf.hex_6e.Thm_GlobalTheory_ThetaCoord_lab_pow
import Theorems.hex_0b.hex_d6.Thm_GlobalTheory_ThetaCoord_lab_single
import Theorems.hex_d8.hex_81.Thm_GlobalTheory_ThetaCoord_lab_zero
import Theorems.hex_db.hex_8f.Thm_GlobalTheory_ThetaCoord_levelBasis_pow
import Theorems.hex_7c.hex_e0.Thm_GlobalTheory_ThetaCoord_levelPoint_eq_lab
import Theorems.hex_d6.hex_1b.Thm_GlobalTheory_ThetaCoord_pow_eq_one_iff
import Theorems.hex_79.hex_fa.Thm_GlobalTheory_ThetaCoord_weilIs_lab
import Theorems.hex_81.hex_46.Thm_GlobalTheory_ThetaCoord_weilIs_levelBasis
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_2a.hex_ca.Thm_GlobalTheory_theta_coordinates
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open TwoLevels ThetaCoord
namespace GlobalTheory
theorem _root_.solution : Out.Laws → ∀ (g n j N' : ℕ), Odd n → N' = n ^ j → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (hg : P.g = g) (ze : Γ(Sp K, ⊤)ˣ) (lev lev' : Out.Level P (N' ^ 2) ze) (v : (Fin (2 * g) → ZMod (N' ^ 2)) → Γ((Out.baseOver (Sp K)).left, ⊤)), Out.IsThetaPt P N' (levelPoint lev hg) v → Out.IsThetaPt P N' (levelPoint lev' hg) v → (∀ i, levelBasis lev hg i ^ N' = levelBasis lev' hg i ^ N') → (∀ c : Fin (2 * g) → ZMod (N' ^ 2), ∃ d : Fin (2 * g) → ZMod (N' ^ 2), v (c + n • d) ≠ 0) → ∀ i, levelBasis lev hg i = levelBasis lev' hg i := by
  intro hLaw g n j N' hn hN K _ _ P hg ze lev lev' v hv hv' hm hs
  have hG := hLaw.globalFns
  have := P.isAb.comm
  have ho : Odd N' := hv.1
  have : NeZero (N' ^ 2) := ⟨ho.pow.pos.ne'⟩
  have hp := levelBasis_pow lev hg
  have hp' := levelBasis_pow lev' hg
  have inj := levelPoint_injective lev hg
  choose s hs' using fun i => (pow_eq_one_iff (Nat.mul_one (N' ^ 2)).symm lev hg _).1 (hp' i)
  let σ := Fintype.linearCombination (ZMod (N' ^ 2)) s
  have e : ∀ a, levelPoint lev' hg a = levelPoint lev hg (σ a) := fun a => by
    rw [levelPoint_eq_lab, levelPoint_eq_lab]
    refine char_ext (lab (levelBasis lev' hg)) (fun a => lab (levelBasis lev hg) (σ a)) (lab_add hp')
      (fun a b => by rw [map_add, lab_add hp]) (fun i => ?_) a
    rw [lab_single hp', ← hs' i, pow_one, levelPoint_eq_lab, Fintype.linearCombination_apply_single, one_smul]
  have hw : ∀ (l : Out.Level P (N' ^ 2) ze) a b, Out.WeilIs P.A P.L (N' ^ 2 : ℕ) (levelPoint l hg a) (levelPoint l hg b)
      (ze ^ (labelSymp a b).val) := fun l a b => by
    rw [levelPoint_eq_lab]
    exact weilIs_lab hG P (levelBasis_pow l hg) (ze := ze) l.prim.pow_eq_one (weilIs_levelBasis l hg)
      (fun a b => ((hLaw.weil _ P _ _).1 _ _ (lab_pow (levelBasis_pow l hg) a)
        (lab_pow (levelBasis_pow l hg) b)).exists) a b
  have hσ : ∀ a b, labelSymp (σ a) (σ b) = labelSymp a b := fun a b => by
    have h := hw lev' a b
    rw [e, e] at h
    exact ZMod.val_injective _ (lev.prim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (CommutatorPairing.weilIs_unique hG P.isAb P.isLB (hw lev _ _) h))
  have hN' : ∀ a, N' • σ a = N' • a := fun a => inj (by
    have h := e a
    rw [levelPoint_eq_lab, levelPoint_eq_lab] at h
    rw [levelPoint_eq_lab, lab_nsmul hp, lab_nsmul hp, ← h]
    exact char_ext (fun a => lab (levelBasis lev' hg) a ^ N') (fun a => lab (levelBasis lev hg) a ^ N')
      (fun a b => by rw [lab_add hp', mul_pow]) (fun a b => by rw [lab_add hp, mul_pow])
      (fun i => by rw [lab_single hp', lab_single hp, hm]) a)
  have C := (theta_coordinates hLaw g N' 1 (N' ^ 2) N' rfl (Nat.one_mul _).symm).1 (Sp K) P hg ze
  obtain ⟨⟨th, t, hth, ht⟩, H⟩ := C lev v hv
  obtain ⟨H, hr⟩ := H th t hth ht
  have H' := ((C lev' v hv').2 th (fun a => t (σ a)) hth (by
    obtain ⟨s₁, α, U, hα, h₁, hU, h₂⟩ := ht
    exact ⟨s₁, α, fun a => U (σ a), hα, h₁, fun a => by beta_reduce; rw [e]; exact hU _, fun a => h₂ _⟩)).1 0
  replace H := H 0
  have z : ∀ l : Out.Level P (N' ^ 2) ze, levelPoint l hg 0 ^ N' = 1 := fun l => by
    rw [levelPoint_eq_lab, lab_zero, one_pow]
  rw [z] at H H'
  obtain ⟨τ, hτ⟩ := DVR.exists_gen_of_local P.L P.isLB (K := Fin 1)
    (fun _ => (1 : Out.baseOver (Sp K) ⟶ P.A).left) (fun _ => ((N' ^ 2 : ℕ) : ℤ))
  obtain ⟨u, hu⟩ := H τ hτ
  obtain ⟨u', hu'⟩ := H' τ hτ
  have z₁ : ∀ a : Fin (2 * g) → ZMod (N' ^ 2), thetaCoordExp N' 1 a 0 = 0 := fun a => by
    simp [thetaCoordExp, labelSymp]
  have z₂ : ∀ a : Fin (2 * g) → ZMod (N' ^ 2), thetaCoordIdx N' 1 a 0 = a := fun a => by
    simp [thetaCoordIdx]
  simp only [z₁, z₂, pow_zero, _root_.mul_one] at hu hu'
  have : IsDomain Γ((Out.baseOver (Sp K)).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  have key := eq_of_proportional (R := Γ((Out.baseOver (Sp K)).left, ⊤)) hn hN (ζ := ze) lev.prim σ hσ hN' v u u'
    (fun a => (value_eq_mul P.isLB (one_smul _ _).symm (hu (σ a)) (hu' a)).trans (_root_.one_mul _))
    (fun a b => (Units.mul_right_inj u).1
      ((value_eq_mul P.isLB (hr a b) (hu a) (hu _)).trans (mul_left_comm _ _ _))) hs
  intro i
  have h := e (Pi.single i 1)
  rw [key, levelPoint_eq_lab, levelPoint_eq_lab, lab_single hp', lab_single hp] at h
  exact h.symm
end GlobalTheory

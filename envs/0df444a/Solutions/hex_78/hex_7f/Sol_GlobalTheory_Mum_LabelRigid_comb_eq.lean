-- Prove2me | solution 1 for GlobalTheory.Mum.LabelRigid.comb_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:34:25.453481+00:00
-- url     : https://prove2.me/submissions/9e69dccc-7f1c-4ccb-ae73-078a1a1d3a1b

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabTors
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLevelOfIsAlgClosed
import Definitions.hex_a9.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureRationalThetaPointSubfield
import Definitions.hex_e3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointDeterminesAndEndDeterminedTorsion
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelingsEqOfThetaPointPairingsOrderN
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.LabelRigid
open GlobalTheory.LevelOfPairing
variable {G U : Type} [Group G] [CommGroup U] {W : G → G → U → Prop} {M : ℕ}
theorem _root_.solution (cm : ∀ a b : G, Commute a b)
    (hu : ∀ x y : G, x ^ M = 1 → y ^ M = 1 → ∃! c, W x y c)
    (hm : ∀ x x' y c c', W x y c → W x' y c' → W (x * x') y (c * c'))
    (hn : ∀ x : G, x ^ M = 1 → (∀ y, y ^ M = 1 → W x y 1) → x = 1) {I : Type} {y₁ y₂ : I → G}
    (t₁ : ∀ p, y₁ p ^ M = 1) (t₂ : ∀ p, y₂ p ^ M = 1) (s₂ : ∀ y, y ^ M = 1 → ∃ p, y₂ p = y)
    (hw : ∀ p q c, W (y₁ p) (y₁ q) c → W (y₂ p) (y₂ q) c) {r : ℕ} (b : Fin r → I) (a : Fin r → ℕ) (p : I)
    (hp : y₁ p = (List.ofFn fun i => y₁ (b i) ^ a i).prod) : y₂ p = (List.ofFn fun i => y₂ (b i) ^ a i).prod := by
  have h1 : ∀ y, y ^ M = 1 → W 1 y 1 := by
    intro y hy
    obtain ⟨d, hd⟩ := (hu 1 y (_root_.one_pow M) hy).exists
    have h2 := hm _ _ _ _ _ hd hd
    rw [_root_.one_mul] at h2
    have e : d * d = d := (hu 1 y (_root_.one_pow M) hy).unique h2 hd
    have hd1 : d = 1 := by simpa using e
    rwa [hd1] at hd
  have tmul : ∀ x x' : G, x ^ M = 1 → x' ^ M = 1 → (x * x') ^ M = 1 := fun x x' hx hx' => by
    rw [(cm x x').mul_pow, hx, hx', _root_.one_mul]
  have tpow : ∀ (x : G) (n : ℕ), x ^ M = 1 → (x ^ n) ^ M = 1 := fun x n hx => by
    rw [← pow_mul, _root_.mul_comm, pow_mul, hx, _root_.one_pow]
  have hinv : ∀ x : G, x ^ M = 1 → x⁻¹ ^ M = 1 := fun x hx => by rw [inv_pow, hx, inv_one]
  have Wpow : ∀ x y c (n : ℕ), W x y c → y ^ M = 1 → W (x ^ n) y (c ^ n) := by
    intro x y c n hxy hy
    induction n with
    | zero => simpa using h1 y hy
    | succ n ih => rw [pow_succ, pow_succ]; exact hm _ _ _ _ _ ih hxy
  have key : ∀ q (r : ℕ) (b : Fin r → I) (a : Fin r → ℕ), ∃ C,
      W (List.ofFn fun i => y₁ (b i) ^ a i).prod (y₁ q) C ∧
      W (List.ofFn fun i => y₂ (b i) ^ a i).prod (y₂ q) C ∧
      ((List.ofFn fun i => y₂ (b i) ^ a i).prod) ^ M = 1 := by
    intro q r
    induction r with
    | zero =>
      intro b a
      exact ⟨1, by simpa using h1 _ (t₁ q), by simpa using h1 _ (t₂ q), by simp⟩
    | succ r ih =>
      intro b a
      obtain ⟨C, hC1, hC2, hC3⟩ := ih (fun i => b i.succ) (fun i => a i.succ)
      obtain ⟨c, hc⟩ := (hu (y₁ (b 0)) (y₁ q) (t₁ _) (t₁ q)).exists
      refine ⟨c ^ a 0 * C, ?_, ?_, ?_⟩
      · rw [List.ofFn_succ, List.prod_cons]; exact hm _ _ _ _ _ (Wpow _ _ _ _ hc (t₁ q)) hC1
      · rw [List.ofFn_succ, List.prod_cons]; exact hm _ _ _ _ _ (Wpow _ _ _ _ (hw _ _ _ hc) (t₂ q)) hC2
      · rw [List.ofFn_succ, List.prod_cons]; exact tmul _ _ (tpow _ _ (t₂ _)) hC3
  obtain ⟨_, _, _, hP₂⟩ := key p r b a
  have hx : (y₂ p * ((List.ofFn fun i => y₂ (b i) ^ a i).prod)⁻¹) ^ M = 1 := tmul _ _ (t₂ p) (hinv _ hP₂)
  have hfin := hn _ hx (fun y hy => by
    obtain ⟨q, rfl⟩ := s₂ y hy
    obtain ⟨C, hC1, hC2, -⟩ := key q r b a
    rw [← hp] at hC1
    have hp2 := hw _ _ _ hC1
    obtain ⟨c', hc'⟩ := (hu _ (y₂ q) (hinv _ hP₂) (t₂ q)).exists
    have e1 := hm _ _ _ _ _ hC2 hc'
    rw [_root_.mul_inv_cancel] at e1
    have hcc : C * c' = 1 := (hu 1 (y₂ q) (_root_.one_pow M) (t₂ q)).unique e1 (h1 _ (t₂ q))
    have e2 := hm _ _ _ _ _ hp2 hc'
    rwa [hcc] at e2)
  exact mul_inv_eq_one.mp hfin

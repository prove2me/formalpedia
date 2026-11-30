-- Prove2me | solution 1 for GlobalTheory.St.G.Unimod.exists_unitary_of_selfDualAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:23:53.679425+00:00
-- url     : https://prove2.me/submissions/dcac1db7-54db-4344-9a9a-bf38b4603cc9

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_da.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryOfSelfDualAtPlace
import Theorems.hex_cc.hex_95.Thm_GlobalTheory_St_G_Unimod_exists_orthonormal
import Theorems.hex_d1.hex_32.Thm_GlobalTheory_St_G_Unimod_exists_unitary
import Theorems.hex_ed.hex_c5.Thm_GlobalTheory_St_G_Unimod_exists_frame
import Theorems.hex_26.hex_fb.Thm_GlobalTheory_St_G_Unimod_sigR_sigR
import Theorems.hex_67.hex_05.Thm_GlobalTheory_St_G_Unimod_normal_form
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_7b.hex_d8.Thm_GlobalTheory_SemiLocalFrame_exists_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Unimod
namespace GlobalTheory.St.G.Unimod
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (L M : Submodule (𝓞 E) (Fin n → E)), IsLat L → IsLat M → ∀ (v : HeightOneSpectrum (𝓞 F)), SelfDualAt cm.sig J v L → SelfDualAt cm.sig J v M → ∃ h ∈ UPts cm.sig J (v.adicCompletion F), ∀ x, x ∈ loc v L ↔ h.1 *ᵥ x ∈ loc v M := by
  intro F E _ _ _ _ _ _ cm n J hJ hd L M hL hM v sL sM
  have hσ : ∀ x, cm.sig (cm.sig x) = x := fun x => star_star x
  have hnf := normal_form v cm.sig hσ (fun x hx => (cm.fixed x).1 hx) cm.cmUnram.2.2 (n := n)
  have hJ' : IsHerm (sigR cm.sig (v.adicCompletion F))
      (J.map (inclE (F := F) (v.adicCompletion F))) := by
    ext i j
    exact congrArg (inclE (F := F) (v.adicCompletion F)) (congrFun (congrFun hJ i) j)
  have hd' : IsUnit (J.map (inclE (F := F) (v.adicCompletion F))).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hd.isUnit.map _
  obtain ⟨g, hg⟩ := exists_frame v hL
  obtain ⟨g', hg'⟩ := exists_frame v hM
  obtain ⟨k, hk, h⟩ := exists_orthonormal _ (sigR_sigR v _ hσ) _ (sigR_mem v _) hnf hJ' hd'
    (loc v L) g hg sL
  obtain ⟨k', hk', h'⟩ := exists_orthonormal _ (sigR_sigR v _ hσ) _ (sigR_mem v _) hnf hJ' hd'
    (loc v M) g' hg' sM
  exact exists_unitary _ hk hk' h h'
end GlobalTheory.St.G.Unimod

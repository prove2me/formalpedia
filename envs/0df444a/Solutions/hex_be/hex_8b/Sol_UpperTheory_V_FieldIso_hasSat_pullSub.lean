-- Prove2me | solution 1 for UpperTheory.V.FieldIso.hasSat_pullSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:52:45.852604+00:00
-- url     : https://prove2.me/submissions/5a1837db-ea17-4c6a-b5cd-93c96703e9c0

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
import Theorems.hex_71.hex_e8.Thm_UpperTheory_V_FieldIso_hasSatGL_of_equiv
import Theorems.hex_08.hex_12.Thm_UpperTheory_V_FieldIso_valued_compEquiv
import Theorems.hex_5f.hex_b1.Thm_UpperTheory_V_FieldIso_finMap_locGL
import Theorems.hex_0d.hex_43.Thm_Formalism_L2_Host_CT_plMap_plMap_symm
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host Formalism.L2.Host.CT GlobalTheory.CuspRep
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.FieldIso
variable {E F : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field F] [NumberField F] [IsTotallyComplex F] {a : ℕ}
variable (j : E ≃+* F)
namespace UpperTheory.V.FieldIso
theorem _root_.solution {π : CuspSub F a} {w : HeightOneSpectrum (𝓞 E)} {B : Multiset ℂˣ}
    (h : (CG.mk π).HasSat (plMap j w) B) : (CG.mk (pullSub j π)).HasSat w B := by
  obtain ⟨v, rfl⟩ : ∃ v, plMap j.symm v = w := ⟨_, plMap_symm_plMap j w⟩
  rw [plMap_plMap_symm] at h
  rw [CG.hasSat_mk] at h ⊢
  refine hasSatGL_of_equiv (compEquiv j.symm v) (valued_compEquiv j.symm v) (absNorm_plMap j.symm v)
    ((pull a j).submoduleMap π.V) (fun g x => ?_) h
  refine Subtype.ext ((act_pull j (.fin _) x.1).trans ?_)
  rw [opMap, finMap_locGL]
  rfl
end UpperTheory.V.FieldIso

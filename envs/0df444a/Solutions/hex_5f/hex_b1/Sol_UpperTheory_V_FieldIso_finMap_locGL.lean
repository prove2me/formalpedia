-- Prove2me | solution 1 for UpperTheory.V.FieldIso.finMap_locGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:52:06.05661+00:00
-- url     : https://prove2.me/submissions/62621b20-0854-4547-84d6-9bfe4a82f878

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_39.Thm_Formalism_MainNotions_Lnk_plMap_injective
import Theorems.hex_bc.hex_d4.Thm_GlobalTheory_CuspRep_pLoc_locGL
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_CuspRep_pLoc_locGL_of_ne
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host Formalism.L2.Host.CT GlobalTheory.CuspRep
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.FieldIso
variable {E F : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field F] [NumberField F] [IsTotallyComplex F] {a : ℕ}
variable (j : E ≃+* F)
omit [IsTotallyComplex E] [IsTotallyComplex F]
namespace UpperTheory.V.FieldIso
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin a) (v.adicCompletion F)) :
    GeneralLinearGroup.map (finMap j)
      (locGL E a (plMap j.symm v) (Units.mapEquiv (compEquiv j.symm v).mapMatrix.toMulEquiv g)) = locGL F a v g := by
  have key : ∀ u (k : GL (Fin a) (Af E)), GeneralLinearGroup.map (pLoc F u) (GeneralLinearGroup.map (finMap j) k) =
      GeneralLinearGroup.map (compEquiv j.symm u).symm.toRingHom
        (GeneralLinearGroup.map (pLoc E (plMap j.symm u)) k) := fun u k => rfl
  have key2 : ∀ u, GeneralLinearGroup.map (pLoc F u) (GeneralLinearGroup.map (finMap j)
      (locGL E a (plMap j.symm v) (Units.mapEquiv (compEquiv j.symm v).mapMatrix.toMulEquiv g))) =
      GeneralLinearGroup.map (pLoc F u) (locGL F a v g) := fun u => by
    rw [key]
    by_cases h : u = v
    · subst h
      rw [pLoc_locGL, pLoc_locGL]
      exact Units.ext (Matrix.ext fun _ _ => (compEquiv j.symm u).symm_apply_apply _)
    · rw [pLoc_locGL_of_ne h, pLoc_locGL_of_ne (fun e => h (plMap_injective _ e)), map_one]
  refine Units.ext (Matrix.ext fun i k => FiniteAdeleRing.ext _ fun u => ?_)
  exact congrArg (fun x : GL (Fin a) (u.adicCompletion F) => x.val i k) (key2 u)
end UpperTheory.V.FieldIso

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.FromMackey.fromMackey
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T10:28:58.488797+00:00
-- url     : https://prove2.me/submissions/b5975d55-c7f7-40b9-bffc-5375df3f9bd3

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_e4.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaschkeProperties
import Definitions.hex_59.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsomorphismProperties
import Definitions.hex_e3.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleIffIrreducible
import Definitions.hex_4f.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConsequenceOfMackey
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_CompanionTheory_TyFin_FromMackey_supportUnique
import Theorems.hex_66.hex_11.Thm_GlobalTheory_CompanionTheory_TyFin_FromMackey_sqfreeIrr
import Theorems.hex_cd.hex_51.Thm_GlobalTheory_CompanionTheory_TyFin_FromMackey_sqfreeUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory ReciprocityTheory.Ty.Fin
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.FromMackey
variable (K : Type) [Field K] [Fintype K] [DecidableEq K]
variable {K}
namespace GlobalTheory.CompanionTheory.TyFin.FromMackey
theorem _root_.solution : ReciprocityTheory.Ty.Fin.St.FromMackey :=
  fun _ _ _ _ hMk => ⟨supportUnique hMk, sqfreeIrr hMk, sqfreeUnique hMk⟩
end GlobalTheory.CompanionTheory.TyFin.FromMackey

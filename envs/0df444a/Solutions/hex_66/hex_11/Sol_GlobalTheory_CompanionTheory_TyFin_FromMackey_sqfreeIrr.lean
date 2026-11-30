-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.FromMackey.sqfreeIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T10:18:29.715964+00:00
-- url     : https://prove2.me/submissions/d39fce2a-ea8d-49f3-8da5-ca643ad6d13f

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_e4.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaschkeProperties
import Definitions.hex_59.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsomorphismProperties
import Definitions.hex_e3.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleIffIrreducible
import Definitions.hex_4f.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConsequenceOfMackey
import Theorems.hex_36.hex_d5.Thm_GlobalTheory_CompanionTheory_TyFin_FromMackey_cuspIso_refl
import Theorems.hex_4e.hex_25.Thm_GlobalTheory_CompanionTheory_TyFin_Maschke_maschkeFacts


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
theorem _root_.solution (hMk : MackeyCusp K) : SqfreeIrr K := by
  intro n s b lam hb hl hd
  have hM : ReciprocityTheory.Ty.Fin.St.MaschkeFacts := GlobalTheory.CompanionTheory.TyFin.Maschke.maschkeFacts
  have hcard := hMk n s s b b lam lam hb hb hl hl
  haveI : Unique {π : Fin s ≃ Fin s // ∀ c, CuspIso K (lam c) (lam (π c))} :=
    { default := ⟨Equiv.refl _, fun c => cuspIso_refl K (lam c)⟩
      uniq := fun ⟨π, h⟩ => Subtype.ext (Equiv.ext fun c => (hd c (π c) (h c)).symm) }
  rw [Nat.card_unique] at hcard
  exact hM.2.2.1 (GL (Fin n) K) _ (hcRep K b lam) hcard
end GlobalTheory.CompanionTheory.TyFin.FromMackey

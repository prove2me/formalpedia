-- Prove2me | solution 1 for GlobalTheory.Triple.Model.exists_tameTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:32:14.565122+00:00
-- url     : https://prove2.me/submissions/2e5cab2e-d9ef-4f3d-8de6-a987f12ebb0b

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_bd.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharsOfReading
import Theorems.hex_80.hex_ec.Thm_GlobalTheory_GalChar_hostHeckeFrame_tame_galois_characters
import Theorems.hex_9a.hex_d8.Thm_GlobalTheory_GalChar_inertialOrderFifteenChar_auxiliaryPrime_spec
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_GalChar_notMem_of_ne
import Theorems.hex_c7.hex_e0.Thm_GlobalTheory_Triple_eExp_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Triple GlobalTheory.Triple.Model
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.L2.Host (HChar CharFrame embLL0 eExp ValLL0)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ block)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE toFb)
open scoped TensorProduct
variable {D : D7}
variable (C : CharFrame D) (art : Ideles D.host.E →* Gab D.host.E D.nd.Om)
variable {C art}
namespace GlobalTheory.Triple.Model
theorem _root_.solution (ha : IsGlobalArtin art) (hP : ∀ k v, C.P.Div k (D.naut.plGw k v)) : ∃ c, TameTie C art c := by
  have H := fun k v => GlobalTheory.GalChar.hostHeckeFrame_tame_galois_characters (hframe C) ha eExp_int D.nd.g_split k (D.naut.plGw k v) (hP k v) _
    (D.nd.plOm.2 (D.naut.plGw k v)) _ (D.ntypes.tg_gen k v) (D.ntypes.teichC k) (D.ntypes.teichC_inj k)
  choose γ _ hγ using H
  refine ⟨fun k v j => γ k v ^ (2 * (j.1 + 1)), fun k v l _ hl O _ _ _ κ ι j n χ h => hγ k v l hl O κ ι j _ ?_ n χ h⟩
  obtain ⟨h1, -, h3, -, h5⟩ := GlobalTheory.GalChar.inertialOrderFifteenChar_auxiliaryPrime_spec (hframe C) (l := l)
  exact h5.unr _ (GlobalTheory.GalChar.notMem_of_ne (D.host.g_prime k) h1 (h3 k).symm (D.naut.plGw_over k v))
end GlobalTheory.Triple.Model

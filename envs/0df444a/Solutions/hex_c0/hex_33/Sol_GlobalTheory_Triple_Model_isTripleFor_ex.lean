-- Prove2me | solution 1 for GlobalTheory.Triple.Model.isTripleFor_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:44:09.073181+00:00
-- url     : https://prove2.me/submissions/cfa894a1-1e93-4898-82e5-2768a8d53ede

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_bd.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharsOfReading
import Theorems.hex_97.hex_a3.Thm_GlobalTheory_Triple_Model_rd_conj
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_GalChar_sideIso_read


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
variable (D) (C : CharFrame D) {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} (ha : IsGlobalArtin art) (hC : ValLL0 D C)
  (hs : ∀ x : ↥D.LL0, star (x : D.what₂.LL) ∈ D.LL0)
variable {art' : Ideles D.host.E →* Gab D.host.E D.nd.Om} (K : ∀ i, Chars D C art' i) [IsEmpty D.nd.Loc]
include hs
namespace GlobalTheory.Triple.Model
theorem _root_.solution (ha' : IsGlobalArtin art') (hT : TameTie C art' D.nd.chiT) : IsTripleFor C art' (ex D C K) := by
  refine ⟨ha', fun i _ b => ?_, fun _ _ s => s.elim, fun _ _ _ x _ hx => (hx rfl).elim⟩
  refine ⟨⟨(rd D i).κ, GlobalTheory.GalChar.sideIso (rd D i).ι b, (rd D i).κ_alg,
    GlobalTheory.GalChar.sideIso_read (rd D i).read (rd_conj D hs i) b⟩, ⟨fun j => (K i).gal j b, fun j k hk v => ?_⟩,
    fun s => s.elim⟩
  obtain ⟨n, hn⟩ := (K i).gal j b
  exact ⟨_, Or.inr rfl, hT k v _ hk _ _ _ j n _ hn⟩
end GlobalTheory.Triple.Model

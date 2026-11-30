-- Prove2me | solution 1 for GlobalTheory.TripleAdm.gen_adm2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:57:17.233865+00:00
-- url     : https://prove2.me/submissions/18399ffc-70d0-4800-a2bd-a3f10dbf2694

import Mathlib
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_2f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemMaximalIdealIff
import Theorems.hex_a9.hex_b2.Thm_GlobalTheory_TripleAdm_row_clauses
import Theorems.hex_15.hex_86.Thm_GlobalTheory_TripleAdm_isRowOfTriple
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_TripleAdm_blockCharConj
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_6a.hex_36.Thm_Formalism_HC_HostRaw_artin
import Theorems.hex_32.hex_95.Thm_GlobalTheory_GalChar_IsGal_side
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_TripleResidual_admissible_at_of_irreducible_tame
import Theorems.hex_be.hex_7f.Thm_GlobalTheory_TripleResidual_tameOff_all
import Theorems.hex_4e.hex_16.Thm_GlobalTheory_Triple_IsTripleFor_triple
import Theorems.hex_5e.hex_38.Thm_GlobalTheory_Triple_Reading_Induces_resChar
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_TwistDet_cConj_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleAdm
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Formalism.CyclotomicNorms (Fbar rootsBar IsGood IrredOn BB primeToPart)
open GlobalTheory.TameLabels GlobalTheory.TripleResidual
open GlobalTheory.TypeLeaf (WildOne FrobDense)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf IsReduction Zbar GalE toFb)
open GlobalTheory.Triple (IsParam IsResidual Reading IsChars IsTripleWith IsTripleFor IsTripleOf IsTriple muBase hframe jIdx)
open GlobalTheory.TwistDet GlobalTheory.GalChar Formalism.L2.Host
variable {D : D7}
variable {Y : NTw D.R D.host D.what₂ D.LL0 D.nd} {i : Y.Tw} {b : Bool}
variable {C : CharFrame D} {art : Neutral.B1.Ideles D.host.E →* GlobalTheory.HeckeGal.Gab D.host.E D.nd.Om}
variable {Z : NExp D.R D.host D.what₂ D.LL0 D.nd Y}
namespace GlobalTheory.TripleAdm
theorem _root_.solution (hT : IsTripleOf Z) (hW : WildOne D) : BlochKatoReduction.Gen.adm2 Y := by
  intro i hi s
  have hχ := blockCharConj hT
  obtain ⟨C, art, h⟩ := hT
  obtain ⟨ρ, h1, σ, π, r, ν, w, red, h2⟩ := h.triple hi s
  obtain ⟨κ, h3⟩ := isRowOfTriple h.artin h1 h2
  have : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
  have hl := h2.induces.resChar
  obtain ⟨hirr, hrow⟩ := row_clauses Y hW h2.good h2.param hl h2.gal h2.residual
  refine admissible_at_of_irreducible_tame h3 hirr fun k hk v hv A hA => ?_
  refine tameOff_all Y (fun e => hk (e.symm.trans hl)) (D.ntypes.rbar_open σ w) (fun v => (hrow k hk.symm v).1)
    (fun v t ht => ?_) (fun v => ⟨(hrow k hk.symm v).2.1, ?_⟩) hv hA
  · have := hχ i hi _ (Y.side i s) (Y.jS_range i s).1 (Y.jS_range i s).2 k hk _ (D.naut.plGw_over k v) _
      (D.nd.plOm.2 _) t ht _ (cConj_apply Y t)
    rw [← map_inv, MonoidHom.comp_apply, MonoidHom.comp_apply, map_inv]
    exact congrArg _ this
  · obtain ⟨u, hu, e⟩ := h3.2.2.2.2.2 k hk v
    exact ⟨_, D.ntypes.tg_mem k v, fun h0 => (hrow k hk.symm v).2.2 _ u hu (e ▸ h0)⟩
end GlobalTheory.TripleAdm

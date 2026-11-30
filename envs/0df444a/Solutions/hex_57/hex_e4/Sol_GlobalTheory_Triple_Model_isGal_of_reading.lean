-- Prove2me | solution 1 for GlobalTheory.Triple.Model.isGal_of_reading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:54:38.738232+00:00
-- url     : https://prove2.me/submissions/4c2f49b9-afaf-4722-abb8-8571d6a6436b

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_bd.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharsOfReading
import Theorems.hex_f7.hex_af.Thm_GlobalTheory_Triple_Model_toC_eq_of_mem
import Theorems.hex_05.hex_ab.Thm_GlobalTheory_Triple_Model_almostIn_blockChar
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_78.hex_d2.Thm_GlobalTheory_GalChar_IsGal_cont
import Theorems.hex_35.hex_eb.Thm_GlobalTheory_GalChar_IsGal_frob
import Theorems.hex_97.hex_87.Thm_GlobalTheory_GalChar_away_ae
import Theorems.hex_7a.hex_02.Thm_GlobalTheory_GalChar_continuous_units
import Theorems.hex_a8.hex_5f.Thm_GlobalTheory_GalChar_eq_of_frob
import Theorems.hex_90.hex_2a.Thm_GlobalTheory_GalChar_inQ_inj
import Theorems.hex_e2.hex_78.Thm_GlobalTheory_GalChar_isEmbedding_toQ
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_e3.hex_15.Thm_GlobalTheory_Triple_exists_blockChar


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
variable {C : CharFrame D} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} {X : NTw D.R D.host D.what₂ D.LL0 D.nd}
  {i : X.Tw} {b : Bool}
namespace GlobalTheory.Triple.Model
theorem _root_.solution (ha : IsGlobalArtin art) (hC : ValLL0 D C) (ρ ρ' : Reading X i b) {j : Fin D.R.m}
    {χ : GalE D →* (X.O0 i)ˣ} {n} (h : IsGal art ρ.κ ρ.ι (blockChar C (X.l i) j) n χ) :
    ∃ n', IsGal art ρ'.κ ρ'.ι (blockChar C (X.l i) j) n' χ := by
  obtain ⟨χ', n', h'⟩ := exists_blockChar ha hC ρ' j
  have e : GlobalTheory.GalChar.inQ ρ'.κ χ = GlobalTheory.GalChar.inQ ρ'.κ χ' := by
    refine GlobalTheory.GalChar.eq_of_frob ha (GlobalTheory.GalChar.continuous_units _
      ((GlobalTheory.GalChar.isEmbedding_toQ (X.twistBaseCoefficientRing_isAdic i) ρ'.κ_alg).continuous.comp h.2.1)) (h'.cont (X.twistBaseCoefficientRing_isAdic i) ρ'.κ_alg) ?_
    filter_upwards [almostIn_blockChar hC (X.l i) j, GlobalTheory.GalChar.unr_ae (blockChar C (X.l i) j),
      GlobalTheory.GalChar.away_ae (E := D.host.E) (X.l i) (X.lPrime i).out.ne_zero] with v ⟨y, hy⟩ hu hv A hA σ hσ
    have e1 := h.frob ha (Or.inl hv) hu hA hσ
    have e2 := h'.frob ha (Or.inl hv) hu hA hσ
    rw [← hy, ← map_inv₀] at e1 e2
    exact Units.ext (ρ'.ι.injective ((toC_eq_of_mem ρ ρ' e1).trans e2.symm))
  have : χ = χ' := MonoidHom.ext fun g => GlobalTheory.GalChar.inQ_inj ρ'.κ (DFunLike.congr_fun e g)
  exact ⟨n', this ▸ h'⟩
end GlobalTheory.Triple.Model

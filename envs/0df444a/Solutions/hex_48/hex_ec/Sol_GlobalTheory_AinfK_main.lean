-- Prove2me | solution 1 for GlobalTheory.AinfK.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:43:03.705643+00:00
-- url     : https://prove2.me/submissions/c89ae14b-27b6-4ecf-8725-14bbae0164f6

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_31.hex_a8.Thm_GlobalTheory_AinfK_finrank_AK
import Theorems.hex_93.hex_c2.Thm_GlobalTheory_AinfK_frobq_inA
import Theorems.hex_d7.hex_59.Thm_GlobalTheory_AinfK_frobq_bijective
import Theorems.hex_77.hex_2e.Thm_GlobalTheory_AinfK_gal_inA
import Theorems.hex_19.hex_1a.Thm_GlobalTheory_AinfK_gal_frobq
import Theorems.hex_ef.hex_a3.Thm_GlobalTheory_AinfK_thetaK_inA
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_AinfK_thetaK_inO
import Theorems.hex_b7.hex_3c.Thm_GlobalTheory_AinfK_thetaK_gal
import Theorems.hex_f4.hex_0a.Thm_GlobalTheory_AinfK_thetaK_surjective
import Theorems.hex_de.hex_5e.Thm_GlobalTheory_AinfK_red_teich
import Theorems.hex_72.hex_dd.Thm_GlobalTheory_AinfK_red_surjective
import Theorems.hex_0d.hex_cb.Thm_GlobalTheory_AinfK_red_frobq
import Theorems.hex_6d.hex_84.Thm_GlobalTheory_AinfK_red_gal
import Theorems.hex_93.hex_8f.Thm_GlobalTheory_AinfK_complete_pair
import Theorems.hex_08.hex_f8.Thm_GlobalTheory_AinfK_ker_thetaK
import Theorems.hex_67.hex_47.Thm_GlobalTheory_MemLoc_FundOnto_untilt_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
namespace GlobalTheory.AinfK
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l),
    Nat.card (ResidueField ↥(OL K)) = l ^ Module.finrank ℚ_[l] ↥(K0 K) ∧
    IsDomain (AK K) ∧ Module.Free (Ainf l) (AK K) ∧
    Module.finrank (Ainf l) (AK K) = Module.finrank ↥(K0 K) ↥K.1 ∧
    (∀ ϖ : OCb l, ¬ IsUnit ϖ →
      IsAdicComplete (Ideal.span {(l : AK K), inA K (WittVector.teichmuller l ϖ)}) (AK K)) ∧
    (∀ a, frobq K (inA K a) = inA K ((⇑(Per.φA l))^[Module.finrank ℚ_[l] ↥(K0 K)] a)) ∧
    Function.Bijective (frobq K) ∧
    (∀ (g : ↥(GK K)) a, gal K g (inA K a) = inA K (Per.σA (g : GQ l) a)) ∧
    (∀ (g : ↥(GK K)) x, gal K g (frobq K x) = frobq K (gal K g x)) ∧
    (∀ a, thetaK K (inA K a) = Per.θ l a) ∧ (∀ c, thetaK K (inO K c) = intToOC K c) ∧
    Function.Surjective (thetaK K) ∧
    (∀ (g : ↥(GK K)) x, thetaK K (gal K g x) = Per.σO (g : GQ l) (thetaK K x)) ∧
    (∀ a, red K (inA K a) = a.coeff 0) ∧ Function.Surjective (red K) ∧
    (∀ (g : ↥(GK K)) x, red K (gal K g x) = Per.σF (g : GQ l) (red K x)) ∧
    (∀ x, red K (frobq K x) = red K x ^ l ^ Module.finrank ℚ_[l] ↥(K0 K)) ∧
    (∃ π : ↥(OL K), Irreducible π) ∧
    ∀ π : ↥(OL K), Irreducible π →
      (∀ ϖ : OCb l, ¬ IsUnit ϖ →
        IsAdicComplete (Ideal.span {inO K π, inA K (WittVector.teichmuller l ϖ)}) (AK K)) ∧
      RingHom.ker (red K) = Ideal.span {inO K π} ∧ (∃ p : OCb l, p.untilt = intToOC K π) ∧
      ∀ p : OCb l, p.untilt = intToOC K π →
        RingHom.ker (thetaK K) = Ideal.span {inA K (WittVector.teichmuller l p) - inO K π} := by
  intro l _ K
  exact ⟨card_res K, inferInstance, inferInstance, finrank_AK K,
    fun ϖ h => complete_pair (by rw [map_natCast, CharP.cast_eq_zero]) (by rwa [red_teich]), frobq_inA K,
    frobq_bijective K, gal_inA, gal_frobq, thetaK_inA, thetaK_inO, thetaK_surjective K, thetaK_gal, red_inA,
    red_surjective K, red_gal, red_frobq, exists_unif, fun π hπ =>
      ⟨fun ϖ h => complete_pair (red_inO_eq_zero hπ.not_isUnit) (by rwa [red_teich]), ker_red hπ,
        GlobalTheory.MemLoc.FundOnto.untilt_surjective l _, fun p hp => ker_thetaK hπ hp⟩⟩
end GlobalTheory.AinfK

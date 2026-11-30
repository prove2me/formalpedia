-- Prove2me | solution 1 for GlobalTheory.TwSec.loc_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:38:22.798482+00:00
-- url     : https://prove2.me/submissions/bdf035e8-9dbd-4a0d-bd59-59882369fb91

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_43.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLift
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistModuleFreeAndGeneratorSummand
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGenerated
import Theorems.hex_e2.hex_73.Thm_GlobalTheory_TwSec_res_comp
import Theorems.hex_3e.hex_25.Thm_GlobalTheory_TwSec_loc_all
import Theorems.hex_83.hex_16.Thm_GlobalTheory_TwSec_loc_mono
import Theorems.hex_f1.hex_ea.Thm_GlobalTheory_TwSec_loc_trans
import Theorems.hex_2d.hex_6d.Thm_GlobalTheory_TwSec_res_zero
import Theorems.hex_ae.hex_2f.Thm_GlobalTheory_TwSec_fsec_zero
import Theorems.hex_1a.hex_0b.Thm_GlobalTheory_TwSec_fsec_loc_mult
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_e6.hex_db.Thm_GlobalTheory_EtC_loc_trans
import Theorems.hex_a2.hex_ef.Thm_GlobalTheory_EtC_toSheafify_loc_bij_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.TwSec
namespace GlobalTheory.TwSec
theorem _root_.solution {q : ℕ} [NeZero q] (i : ℤ) (U : Scheme.{0}) (y : Sec (tw q i) U) :
    Loc U fun V g => Sec.res g y = 0 ∨ ∃ (ζ : Prim q Γ(V, ⊤)) (c : ℕ), Sec.res g y = c • twGen i ζ := by
  refine loc_trans (loc_mono ((GlobalTheory.EtC.toSheafify_loc_bij_lift (ZMod q) (twP q i)).1 U y) ?_)
  rintro V g ⟨x, hx⟩
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hx' : fsec q i f = Sec.res g y := hx
  rcases isEmpty_or_nonempty (Prim q Γ(V, ⊤)) with hP | hne
  · refine loc_all fun W k => Or.inl ?_
    have hf : f = 0 := Finsupp.ext fun ζ => (hP.false ζ).elim
    rw [res_comp, ← hx', hf]
    show Sec.res k (fsec q i (0 : Prim q Γ(V, ⊤) →₀ ULift.{1} (ZMod q))) = 0
    rw [fsec_zero, res_zero]
  · obtain ⟨ζ⟩ := hne
    refine loc_mono (fsec_loc_mult i ζ f) fun W k h => ?_
    obtain ⟨c, hc⟩ := h
    refine Or.inr ⟨ζ.map k.appTop.hom, c, ?_⟩
    rw [res_comp, ← hx']
    exact hc
end GlobalTheory.TwSec

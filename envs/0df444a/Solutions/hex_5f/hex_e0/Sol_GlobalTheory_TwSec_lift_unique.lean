-- Prove2me | solution 1 for GlobalTheory.TwSec.lift_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:35:11.628072+00:00
-- url     : https://prove2.me/submissions/66fda01a-64ea-4181-8c57-9337c1d011c2

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_43.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLift
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistModuleFreeAndGeneratorSummand
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGenerated
import Theorems.hex_bc.hex_14.Thm_GlobalTheory_TwSec_liftU_single
import Theorems.hex_b8.hex_3a.Thm_GlobalTheory_TwSec_liftU_nat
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
theorem _root_.solution {q : ℕ} [NeZero q] (i : ℤ) (M : Shv (ZMod q)) (e : ∀ U : Scheme.{0}, Prim q Γ(U, ⊤) → Sec M U)
    (he : ∀ (V U : Scheme.{0}) (g : V ⟶ U) ζ, Sec.res g (e U ζ) = e V (ζ.map g.appTop.hom))
    (hr : ∀ (U : Scheme.{0}) (ζ ξ : Prim q Γ(U, ⊤)) (a : (ZMod q)ˣ), ξ.1 = ζ.1 ^ (a : ZMod q).val →
      e U ξ = ((a ^ i : (ZMod q)ˣ) : ZMod q).val • e U ζ) :
    ∃! φ : tw q i ⟶ M, ∀ U ζ, Sec.map φ (twGen i ζ) = e U ζ := by
  let ψ : twP q i ⟶ M.obj :=
    { app := fun U => ModuleCat.ofHom (liftU i M U.unop (e U.unop) (hr U.unop))
      naturality := by
        intro U V g
        ext : 1
        apply Submodule.linearMap_qext
        apply Finsupp.lhom_ext'
        intro ζ
        apply LinearMap.ext_ring
        exact liftU_nat i M e he hr g.unop ζ }
  obtain ⟨φ, hφ, huniq⟩ := (GlobalTheory.EtC.toSheafify_loc_bij_lift (ZMod q) (twP q i)).2.2 M ψ
  have key : ∀ (χ : tw q i ⟶ M) (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)),
      Sec.map χ (twGen i ζ) = ((toSheafify Scheme.etaleTopology (twP q i) ≫ χ.hom).app (op U)).hom
        (Submodule.Quotient.mk (Finsupp.single ζ 1)) := fun _ _ _ => rfl
  refine ⟨φ, fun U ζ => ?_, fun φ' hφ' => huniq φ' ?_⟩
  · refine (key φ U ζ).trans ?_
    rw [hφ]
    exact liftU_single i M U (e U) (hr U) ζ
  · ext U : 2
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    apply Finsupp.lhom_ext'
    intro ζ
    apply LinearMap.ext_ring
    have h2 := (key φ' U.unop ζ).symm.trans (hφ' U.unop ζ)
    exact h2.trans (liftU_single i M U.unop (e U.unop) (hr U.unop) ζ).symm
end GlobalTheory.TwSec

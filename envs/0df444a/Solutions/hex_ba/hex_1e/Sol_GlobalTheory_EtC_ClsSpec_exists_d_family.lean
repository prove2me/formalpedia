-- Prove2me | solution 1 for GlobalTheory.EtC.ClsSpec.exists_d_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:15:44.706134+00:00
-- url     : https://prove2.me/submissions/71c72273-cc8a-4a68-8d58-0b146e11f651

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Theorems.hex_7a.hex_1a.Thm_GlobalTheory_EtC_ClsSpec_res_zero
import Theorems.hex_9c.hex_8e.Thm_GlobalTheory_EtC_ClsSpec_res_map
import Theorems.hex_20.hex_e1.Thm_GlobalTheory_EtC_ClsSpec_d_d
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
import Theorems.hex_e3.hex_af.Thm_GlobalTheory_EtC_ClsSpec_sep
import Theorems.hex_06.hex_56.Thm_GlobalTheory_EtC_ClsSpec_glue_family
import Theorems.hex_02.hex_2a.Thm_GlobalTheory_EtC_ClsSpec_kum_d_eq
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_EtC_ClsSpec_root_loc
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.ClsSpec
variable {R : Type} [CommRing R]
variable {q : ℕ} {t : ∀ U : Scheme.{0}, (Γ(U, ⊤))ˣ → Sec ((res _ (tw q 1)).X 0) U}
namespace GlobalTheory.EtC.ClsSpec
theorem _root_.solution [NeZero q] (ht : IsKum q t) {E : Spc} {p : ℕ}
    (hq : ∀ (U : Scheme.{0}) (_ : Sx E p U), IsUnit (q : Γ(U, ⊤))) (u : ∀ U : Scheme.{0}, Sx E p U → (Γ(U, ⊤))ˣ)
    (hu : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), u V (x.res g) = umap g (u U x)) :
    ∃ a : ∀ U : Scheme.{0}, Sx E p U → Sec ((res _ (tw q 1)).X 1) U,
      (∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), Sec.res g (a U x) = a V (x.res g)) ∧
      (∀ U x, Sec.map ((res _ (tw q 1)).d 1 2) (a U x) = 0) ∧
      ∀ (U : Scheme.{0}) (x : Sx E p U) (v : (Γ(U, ⊤))ˣ), v ^ q = u U x → a U x = Sec.map ((res _ (tw q 1)).d 0 1) (t U v) := by
  obtain ⟨a, ha, hs⟩ := glue_family ((res _ (tw q 1)).X 1) (E := E) (p := p)
    (fun U x s => ∃ v, v ^ q = u U x ∧ s = Sec.map ((res _ (tw q 1)).d 0 1) (t U v))
    (fun U x => loc_mono (root_loc (hq U x) (u U x)) fun V g ⟨v, hv⟩ => ⟨_, v, hv.trans (hu V U g x).symm, rfl⟩)
    (by
      rintro V U g x s ⟨v, hv, rfl⟩
      exact ⟨umap g v, by rw [← map_pow, hv, hu], by rw [res_map, ht.1 V U g v (hq U x)]⟩)
    (by rintro U x s s' ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩; exact kum_d_eq ht (hq U x) (hv.trans hw.symm))
  refine ⟨a, ha, fun U x => sep (loc_mono (root_loc (hq U x) (u U x)) fun V g ⟨v, hv⟩ => ?_),
    fun U x v hv => hs U x _ ⟨v, hv, rfl⟩⟩
  rw [res_map, ha, hs V _ _ ⟨v, hv.trans (hu V U g x).symm, rfl⟩, d_d, res_zero]
end GlobalTheory.EtC.ClsSpec

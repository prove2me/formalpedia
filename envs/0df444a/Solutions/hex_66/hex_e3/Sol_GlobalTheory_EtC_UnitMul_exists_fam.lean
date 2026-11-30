-- Prove2me | solution 1 for GlobalTheory.EtC.UnitMul.exists_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:18:21.351929+00:00
-- url     : https://prove2.me/submissions/58ea2c7d-ea46-4d4e-a2d2-9ed2be8d53b1

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Definitions.hex_4a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionMultiplicationChainMap
import Theorems.hex_40.hex_38.Thm_GlobalTheory_EtC_UnitMul_glue_sec
import Theorems.hex_b8.hex_0b.Thm_GlobalTheory_EtC_UnitMul_good_res
import Theorems.hex_61.hex_48.Thm_GlobalTheory_EtC_UnitMul_good_prim
import Theorems.hex_69.hex_f4.Thm_GlobalTheory_EtC_UnitMul_good_zero
import Theorems.hex_cd.hex_3e.Thm_P2M_GlobalTheory_EtC_UnitMul_localization__a403ccbe51cd
import Theorems.hex_b0.hex_55.Thm_GlobalTheory_EtC_UnitMul_good_uniq
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.UnitMul
open ClsSpec
variable {R : Type} [CommRing R]
variable {q : ℕ} [NeZero q] {i k : ℤ} (μ : Pair (res _ (tw q 0)) (res _ (tw q i)) (res _ (tw q k)))
  {D : Cx (ZMod q)} (ι : D ⟶ res _ (tw q i))
variable {ι}
namespace GlobalTheory.EtC.UnitMul
theorem _root_.solution (hD : ∀ n U (a : Sec ((res _ (tw q i)).X n) U), (∃ b, Sec.map (ι.f n) b = a) ↔
      Loc U fun V g => IsUnit (q : Γ(V, ⊤)) ∨ Sec.res g a = 0) (s : ℤ) :
    ∃ a : ∀ U : Scheme.{0}, Sec (D.X s) U → Sec ((res _ (tw q k)).X s) U,
      (∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sec (D.X s) U), Sec.res g (a U x) = a V (Sec.res g x)) ∧
      ∀ (U : Scheme.{0}) (x : Sec (D.X s) U) (c : Sec ((res _ (tw q k)).X s) U), Good μ ι s x c → a U x = c :=
  glue_sec _ _ (fun U x c => Good μ ι s x c)
    (fun U x => ClsSpec.loc_mono (localization₂ hD x) fun V g h => h.elim (fun ⟨ζ⟩ => ⟨_, good_prim μ ι s ζ _⟩)
      (fun h0 => ⟨0, good_zero μ ι s _ h0⟩))
    (fun V U g x c h => good_res μ ι g h)
    (fun U x c c' h h' => good_uniq μ hD x c c' h h')
end GlobalTheory.EtC.UnitMul

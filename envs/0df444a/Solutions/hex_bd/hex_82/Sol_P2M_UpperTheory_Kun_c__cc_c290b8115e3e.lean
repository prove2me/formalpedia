-- Prove2me | solution 1 for P2M_UpperTheory_Kun_c__cc_c290b8115e3e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:52:25.787171+00:00
-- url     : https://prove2.me/submissions/94dc4fc6-70c2-447a-bbbf-b58984b501bf

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_e5.hex_0f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MapZeroS
import Theorems.hex_d8.hex_b1.Thm_UpperTheory_Kun_map_map
import Theorems.hex_7e.hex_85.Thm_UpperTheory_Kun_map_idS
import Theorems.hex_fd.hex_3e.Thm_UpperTheory_Kun_map_zeroS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.Kun
variable {R : Type} [CommRing R]
namespace UpperTheory.Kun
theorem _root_.solution {I Q : Cx R} {T : Scheme.{0}} {s : ℤ} (a : Sec (I.X s) T) (b : Sec (Q.X (s + -1)) T) : c₁ (cc (I := I) (Q := Q) a b) = a := by
  have h1 : ((biprod.inl : I ⟶ LL I Q).f s) ≫ ((biprod.fst : LL I Q ⟶ I).f s) = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, biprod.inl_fst, HomologicalComplex.id_f]
  have h2 : ((biprod.inr : sh Q ⟶ LL I Q).f s) ≫ ((biprod.fst : LL I Q ⟶ I).f s) = 0 := by
    rw [← HomologicalComplex.comp_f, biprod.inr_fst, HomologicalComplex.zero_f]
  unfold cc
  rw [map_add]
  change Sec.map _ (Sec.map _ a) + Sec.map _ (Sec.map _ _) = a
  rw [map_map, map_map, h1, h2, map_idS, map_zeroS, add_zero]
end UpperTheory.Kun

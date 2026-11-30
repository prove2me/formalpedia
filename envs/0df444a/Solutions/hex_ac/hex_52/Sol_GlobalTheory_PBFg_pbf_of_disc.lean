-- Prove2me | solution 1 for GlobalTheory.PBFg.pbf_of_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T01:57:09.015129+00:00
-- url     : https://prove2.me/submissions/bd6a83c1-b190-42dd-a309-96c42f0987c0

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_41.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsStrictlyLE
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturality
import Definitions.hex_ab.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfDiscreteSpaces
import Theorems.hex_28.hex_47.Thm_GlobalTheory_PBFg_inv_lineSp
import Theorems.hex_68.hex_0c.Thm_GlobalTheory_PBFg_inv_of_map
import Theorems.hex_94.hex_b0.Thm_GlobalTheory_PBFg_colLine_line
import Theorems.hex_42.hex_fa.Thm_GlobalTheory_PBFg_pull_cpow
import Theorems.hex_1c.hex_14.Thm_GlobalTheory_PBFg_mk_zcomp_ofHom
import Theorems.hex_37.hex_7d.Thm_GlobalTheory_PBFg_diag_line
import Theorems.hex_d1.hex_af.Thm_GlobalTheory_EtC_a6nat_holds
import Theorems.hex_73.hex_58.Thm_GlobalTheory_EtC_pull_cpow
import Theorems.hex_a6.hex_49.Thm_GlobalTheory_EtC_twIso_line
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_PBFc_pbf_of_model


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
open GlobalTheory GlobalTheory.PBFg
open GlobalTheory.EtC
variable (q : ℕ) {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) (hE : Inv q E)
namespace GlobalTheory.PBFg
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (N : ℕ),
    (∀ (F : PSh) (V : disc.obj F ⟶ ofCat (glCat N)), Inv q (disc.obj F) → PBF q V) →
      ∀ {E : Spc} (V : E ⟶ ofCat (glCat N)), Inv q E → PBF q V := by
  intro q _ N hD E V hE
  have hB := inv_lineSp q
  have hP : Inv q (pullback V (PGL.pr N)) := inv_of_map (pullback.fst V (PGL.pr N)) hE
  choose z hz using fun j : Fin N => CohomologyClass.mk_surjective (cpow q (c1 q (lineSp.line q)) (j : ℕ))
  refine GlobalTheory.PBFc.pbf_of_model q V (ellB q V hE) hE z (fun j => ?_) (fun a j => ?_) hD
  · rw [mk_zcomp_ofHom, hz, pull_cpow q _ hB, (a6nat_holds q).2.2.1 _ _ hB, pull_cpow q _ hP,
      (a6nat_holds q).2.2.1 _ _ hP, twIso_line, diag_line]
  · rw [mk_zcomp_ofHom, hz, pull_cpow q _ hB, (a6nat_holds q).2.2.1 _ _ hB]
    exact congrArg (fun L => cpow q (c1 q L) (j : ℕ)) (colLine_line q hE _)
end GlobalTheory.PBFg

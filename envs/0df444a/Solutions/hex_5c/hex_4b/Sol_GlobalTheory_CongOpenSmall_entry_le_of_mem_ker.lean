-- Prove2me | solution 1 for GlobalTheory.CongOpenSmall.entry_le_of_mem_ker
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:17:51.232608+00:00
-- url     : https://prove2.me/submissions/53a925aa-92a4-4fb0-a2ad-a84c4d1f4416

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
import Theorems.hex_78.hex_81.Thm_GlobalTheory_CongOpenSmall_mk_eq_one_apply_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
theorem solution (t : w.adicCompletionIntegers E) (h : GL (Fin a) (w.adicCompletionIntegers E))
    (hh : h ∈ (Matrix.GeneralLinearGroup.map (n := Fin a) (Ideal.Quotient.mk (Ideal.span {t}))).ker)
    (i j : Fin a) :
    Valued.v (((Matrix.GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) h :
      GL (Fin a) (w.adicCompletion E)) : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j
      - (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j) ≤ Valued.v (t : w.adicCompletion E) := by
  rw [MonoidHom.mem_ker] at hh
  have e := congrArg (fun g : GL (Fin a) (w.adicCompletionIntegers E ⧸ Ideal.span {t}) =>
    g.1 i j) hh
  change Ideal.Quotient.mk _ (h.1 i j) = (1 : Matrix (Fin a) (Fin a) _) i j at e
  exact (mk_eq_one_apply_iff t _ i j).1 e

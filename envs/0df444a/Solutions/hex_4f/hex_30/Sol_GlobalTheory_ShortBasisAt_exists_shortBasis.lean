-- Prove2me | solution 1 for GlobalTheory.ShortBasisAt.exists_shortBasis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:43:59.529663+00:00
-- url     : https://prove2.me/submissions/4c3a7902-5c87-4b71-ac70-d04b54f0f59c

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_7b.hex_0c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_H1algDefStatement
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_97.hex_a3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GramSpace
import Definitions.hex_75.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_QBound
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_56.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_Adm3OfExtension
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_ae.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsReducedBasisLePhiCy
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShortBasisUniformizationLattice
import Theorems.hex_8b.hex_4d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ConjugateMinimaInstance_phiC_rec_eq
import Theorems.hex_eb.hex_f4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_eWL_eq
import Theorems.hex_69.hex_af.Thm_GlobalTheory_PhiTie_exists_reduced_basis_le_phiCy
import Theorems.hex_84.hex_d8.Thm_GlobalTheory_ShortBasisAt_rootDiscriminantDegreeRatio_eq
import Theorems.hex_3a.hex_aa.Thm_GlobalTheory_ToricRank_rank_le_signature
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps.EtaleWeightGaps
open GlobalTheory.PtTie
open GlobalTheory GlobalTheory.ShortBasisAt
theorem solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (T' : CDVR) (io : T.Q.c.F →+* T'.Fr) (e : ℕ) (ho : OverLa la T'.V io e) (z : IntFr (T.Q.Xo j) T.Q.c T' io) (hz : z.IsAlg) (η : T.G.PY j (WeightAlgebra.resCh la)) (hl : T.G.lies j la T' io z η), letI := T.Q.H.starRing; ∀ (C : IntegralChartA3 (T.Q.Xo j) T.Q.c T' io z) (P : PELUnif (maximalIdeal T'.V) C.I.G) (ϖ : T'.V), Irreducible ϖ → ∀ Q : P.D.toPre.X → ℤ, IsQ P.D.toPre ϖ Q → ∃ (r : ℕ) (Φ M0 : ℝ), ShortBasis Q r Φ M0 ∧ r ≤ 2 * D.R.f * D.R.m ∧ M0 ≤ 2 * Real.sqrt (2 * D.R.f * D.R.m) ∧ (D.R.m ≤ j → M0 = 0 ∧ Φ = 0) ∧ Φ ≤ e * (rr0 D * (2 * D.R.f * D.R.m : ℝ) ^ 3 * (recPJ h j hj).phiC la (PtV.mk la ho z hz η hl)) := by
  intro D T h j hj la T' io e ho z hz η hl C P ϖ hϖ Q hQ
  by_cases hm : j < D.R.m
  · obtain ⟨h0, r, b, hr, h1, h2⟩ :=
      GlobalTheory.PhiTie.exists_reduced_basis_le_phiCy D T h j hj hm la T' io e z ho hz η hl C P ϖ hϖ Q hQ
    have hφ : (recPJ h j hj).phiC la (PtV.mk la ho z hz η hl) =
        (ramOverZ la : ℝ) * (T.G.P.loc (T.G.dat j) (WeightAlgebra.resCh la)).phiCy η := by
      rw [← H1algLink.eWL_eq la]
      exact ConjugateMinimaInstance.phiC_rec_eq (recPJ h j hj) hm la _
    rw [hφ, rootDiscriminantDegreeRatio_eq]
    have hr' : (r : ℝ) ≤ 2 * D.R.f * D.R.m := by exact_mod_cast hr
    refine ⟨r, _, _, ⟨by positivity, b, h1, h2⟩, hr, by push_cast; exact le_rfl, fun h' => absurd hm (not_lt.2 h'), ?_⟩
    gcongr
  · letI := io.toAlgebra
    letI := T.Q.H.starRing
    obtain ⟨ρ, hρ, -, hq⟩ := GlobalTheory.ToricRank.rank_le_signature D.host.E T.Q.H (T.Q.Dw j) T.Q.l (T.Q.Xo j) T'.V C.I.G P
      C.I.t' C.I.m2 z.1.x C.I.m1 inferInstance
    have hq' : ρ ≤ D.R.m - j := hq.trans_eq (h.toLawsCore.pins.2.2.2 j hj).2.1
    have h0 : Module.finrank ℤ P.D.toPre.X = 0 := by
      rw [hρ, show ρ = 0 by omega, mul_zero]
    have hφ : (recPJ h j hj).phiC la (PtV.mk la ho z hz η hl) = 0 := if_neg hm
    refine ⟨0, 0, 0, ⟨le_rfl, Module.finBasisOfFinrankEq ℤ _ h0, fun i => i.elim0, fun i => i.elim0⟩, Nat.zero_le _,
      by positivity, fun _ => ⟨rfl, rfl⟩, ?_⟩
    rw [hφ]; simp

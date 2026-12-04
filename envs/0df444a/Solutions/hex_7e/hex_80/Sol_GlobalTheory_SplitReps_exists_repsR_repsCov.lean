-- Prove2me | solution 1 for GlobalTheory.SplitReps.exists_repsR_repsCov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:47.930913+00:00
-- url     : https://prove2.me/submissions/13070521-829b-4d97-9bda-d14c235d957b

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Theorems.hex_72.hex_3f.Thm_GlobalTheory_SplitReps_exists_repsR_repsOK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitReps
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.IndefR.FWT Formalism.L2.DIV
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
namespace GlobalTheory.SplitReps
theorem _root_.solution (hβ : IsSDFrame (Vc D i) (R.βV i) (R.ΛV i) 1) (hV : VStd D i) (K' : Type) [Field K']
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} (Xo : Moduli Dw l) (c : Coeff l)
    {Tp : Type} (tup : Tp → T0) (dδ : Tp → DeltaDat Xo c (Vc D i).rank) :
    ∃ (Cl : Tp → Type) (_ : ∀ t, Fintype (Cl t)) (h : ∀ t, Cl t → GA D (Vc D i))
      (J' : Tp → Subgroup (Bridge.Gf (Vc D i))) (bad : Tp → ℕ)
      (Lh : ∀ t, Cl t → Submodule (𝓞 D.host.E) (Fin (Vc D i).rank → D.host.E)) (gam : ∀ t, Cl t → ℕ) (vol : Tp → K')
      (La : ∀ t, Cl t → GenLat D.host.E (Vc D i).rank) (Nc : ∀ t, Cl t → ℕ),
      (∀ t, RepsR R i (tup t) (h t) (bad t) (J' t) (Lh t) (gam t) (vol t) ∧ vol t ≠ 0) ∧
      (∀ t, 0 < bad t ∧ BadPin (bad t) (D.host.QS * D.host.q) D.host.d (D.host.g 0 * D.host.g 1)) ∧
      RepsCov Xo c Cl dδ bad Lh La Nc gam := by
  have hb : 0 < 2 * (D.host.QS * D.host.q * (D.host.d * (D.host.g 0 * D.host.g 1))) :=
    Nat.mul_pos two_pos (Nat.mul_pos (Nat.mul_pos D.host.QS_pos D.host.hyp.1.pos) (Nat.mul_pos D.host.hyp.2.1.pos
      (Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos)))
  choose Cl fCl h J' bad Lh gam vol La Nc h1 h2 h3 h4 h5 using fun t =>
    exists_repsR_repsOK R i hβ hV K' (tup t) (dδ t).l₂ hb
  refine ⟨Cl, fCl, h, J', bad, Lh, gam, vol, La, Nc, fun t => ⟨h1 t, h3 t⟩,
    fun t => ⟨Nat.pos_of_ne_zero (h1 t).1, dvd_of_mul_right_dvd (h2 t), ?_, ?_, ?_⟩, fun t => ⟨h4 t, h5 t⟩⟩
  · exact dvd_of_mul_right_dvd (dvd_of_mul_left_dvd (h2 t))
  · exact dvd_of_mul_right_dvd (dvd_of_mul_left_dvd (dvd_of_mul_left_dvd (h2 t)))
  · exact dvd_of_mul_left_dvd (dvd_of_mul_left_dvd (dvd_of_mul_left_dvd (h2 t)))
end GlobalTheory.SplitReps

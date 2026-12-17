-- Prove2me | solution 1 for GlobalTheory.Mean4O.CoverInt.potMeas_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:54:59.32656+00:00
-- url     : https://prove2.me/submissions/5b890521-361e-4ad0-86f9-6ae958c9ed6b

import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedChartHolomorphicCompatStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictChernPart
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqDifferencePotentialMeasures
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_91.hex_99.Thm_GlobalTheory_T_transported_chart_holomorphic_compat
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverInt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e}
variable (I : ManIs M Y) {a : Fin (M.n + 1)} {P : LocPot (M.X a)} {j : Fin (M.A a).n}
  {c : AlgChart Y.str (I.ε a) e}
variable [SecondCountableTopology (M.X a)]
namespace GlobalTheory.Mean4O.CoverInt
theorem _root_.solution (hP : IsPotential (M.A a) P) (s : ℤˣ) (c : AlgChart Y.str (I.ε a) e)
    {T : Set (M.X a)} (hT : MeasurableSet T) (h : T ⊆ (tChart I c).source) :
    potMeas I P s T = chartMeas (tChart I c) (fun x => ENNReal.ofReal ((s : ℤ) * potDens I P c x)) T := by
  obtain ⟨hd, hρ⟩ := GlobalTheory.T.transported_chart_holomorphic_compat F Y e M I a P hP
  refine glueMeas_apply _ _ hd (fun c c' y hy hy' => ?_) c hT h
  rw [hρ c c' y hy hy', ← ENNReal.ofReal_mul (sq_nonneg _)]
  ring_nf
end GlobalTheory.Mean4O.CoverInt

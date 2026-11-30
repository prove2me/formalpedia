-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthTie.leafDepthRam_depth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:22:20.218038+00:00
-- url     : https://prove2.me/submissions/b8bef985-3511-400c-9cf0-f18d38c3b397

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Theorems.hex_ed.hex_55.Thm_Formalism_L2_Indef_Tree_DepthTie_tieE
import Theorems.hex_f5.hex_95.Thm_Formalism_L2_Indef_Tree_DepthTie_tieScale
import Theorems.hex_86.hex_8f.Thm_Formalism_L2_Indef_Tree_DepthTie_tieSigma
import Theorems.hex_e3.hex_03.Thm_Formalism_L2_Indef_Tree_DepthTie_sprimeRam
import Theorems.hex_4e.hex_43.Thm_Formalism_L2_Indef_Tree_DepthTie_crudeRam
import Theorems.hex_32.hex_82.Thm_Formalism_L2_Indef_Tree_DepthTie_page_facts
import Theorems.hex_3c.hex_5b.Thm_Formalism_L2_Indef_Tree_DepthCond_content_prime_condition_holds
import Theorems.hex_d9.hex_9d.Thm_Formalism_L2_Indef_Tree_DepthCond_leafDepthRam_of
import Theorems.hex_d6.hex_ee.Thm_Formalism_L2_Indef_Tree_DepthCond_ramification_condition_holds
import Theorems.hex_26.hex_09.Thm_Formalism_L2_Indef_Tree_DepthCond_ramified_discriminant_condition_holds
import Theorems.hex_a8.hex_12.Thm_Formalism_L2_Indef_Tree_DepthCond_rounding_condition_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthTie
open NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.Indef.Tree.DepthCond
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}
  {Dw : ℕ → Datum H} (Xo : ∀ j, Moduli (Dw j) l) (c : Coeff l) [StarRing (𝓞 E)] (Dd : DepData E)
variable {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 c.F) (𝓞 K)]
  [Algebra.IsIntegral (𝓞 c.F) (𝓞 K)] [Algebra (𝓞 E) K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
  (O : OnObj S P oc) (ι : Bs.J → ℕ)
namespace Formalism.L2.Indef.Tree.DepthTie
theorem _root_.solution (N : IndefNum Bs) (Nd : NumDatum)
    (hE : ∀ v j, O.E v j = EAt (Xo := Xo (ι j)) (c := c) (LL := K) Dd v (ι j))
    (hσ : ∀ v j, O.σ v j = sigAt (Dw := Dw (ι j)) (H := H) (LL := K) Dd (ι j))
    (hT : O.T = ((Dd.Q.T : ℕ) : ℝ))
    (hpr : O.g1 = Dd.Q.g1 ∧ O.g2 = Dd.Q.g2 ∧ O.q1 = Dd.Q.q1 ∧ O.dd = Dd.Q.dd ∧ O.sm = Dd.Q.sm) (hsp : PiSplit (H := H) Dd)
    (hstar : ∀ a : 𝓞 E, star a = H.bar a) (hEx : ∀ j, IntChartEx (Xo (ι j)) c) (hSat : ∀ j, ChartSaturated (Xo (ι j)) c)
    (hDom : ∀ j, DomW (Dw (ι j)) (Dd.aL (ι j))) (hcard : ∀ j, Fintype.card (Lt1 (Dw (ι j))) ≤ Dd.nW (ι j))
    (hPg : LeafPage O) (hSz : LeafSizes O) (tF : ContentEqualsDatumContent N Nd ι) (tP : TiePrimes O Nd) (tK : TieFK O Nd)
    (Dk : Bs.J → ℝ) (C₀ : ℝ) (iD : DegScale O (fun j => (DF (Dw (ι j)) (Dd.aL (ι j)) : ℝ)) Dk)
    (iW : DegWeight O Dk C₀) (iP : PageRam O C₀) (iB : WtRam O Nd ι) : LeafDepthRam N O := by
  obtain ⟨⟨p1, p2, p3, p4⟩, -, hqg⟩ := page_facts Dd O hPg hpr
  exact leafDepthRam_of N O Nd ι (e1 c) (e2 c) (nuT Xo c Dd ι) (nuWT Xo c Dd ι) (sWT Xo c Dd ι)
    (s1T Xo c Dd O ι) (fun j => (DF (Dw (ι j)) (Dd.aL (ι j)) : ℝ)) Dk C₀ rounding_condition_holds ramification_condition_holds
    content_prime_condition_holds ramified_discriminant_condition_holds hPg hSz (tieE Xo c Dd O ι hE hT hpr) tF tP tK (tieScale Xo c Dd ι)
    (tieSigma Xo c Dd O ι) (crudeRam Xo c Dd O ι hstar hEx hSat hDom hcard)
    (sprimeRam Xo c Dd O ι hT hpr hσ hsp ⟨p1, p2, p3, p4⟩ hqg) iD iW iP iB
end Formalism.L2.Indef.Tree.DepthTie

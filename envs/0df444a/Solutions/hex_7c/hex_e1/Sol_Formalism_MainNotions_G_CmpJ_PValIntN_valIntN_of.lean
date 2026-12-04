-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PValIntN.valIntN_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:01:46.663592+00:00
-- url     : https://prove2.me/submissions/960608d0-1040-4604-81a0-c6df5789020a

import Definitions.hex_12.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_IntAtJIffN
import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Definitions.hex_c7.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_ColSpanMulUnit
import Definitions.hex_b7.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVin
import Theorems.hex_0c.hex_49.Thm_Formalism_MainNotions_G_CmpJ_PValIntN_le_dual_chart
import Theorems.hex_00.hex_55.Thm_Formalism_MainNotions_G_CmpJ_PValIntN_exB_of_lat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_cc.Thm_Formalism_L2_G_Cmp_CmpHyp0_toHyp
import Theorems.hex_da.hex_51.Thm_Formalism_L2_G_Cmp_tEL_emb
import Theorems.hex_be.hex_18.Thm_Formalism_L2_G_RelativeIndexFlags_gramW_gen
import Theorems.hex_ab.hex_2b.Thm_Formalism_L2_G_RelativeIndexFlags_latO_of
import Theorems.hex_8d.hex_3b.Thm_Formalism_L2_G_RelativeIndexFlags_latW_gen
import Theorems.hex_6c.hex_ed.Thm_Formalism_L2_G_RelativeIndexFlags_valIntAt_of
import Theorems.hex_30.hex_e3.Thm_Formalism_L2_G_RelativeIndexFlags_weylLatticeDescent_holds
import Theorems.hex_3d.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_gramN_det
import Theorems.hex_a1.hex_08.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_forms_involution_eq_host_conj
import Theorems.hex_0c.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_host_conj_involutive
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PValIntN
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
set_option maxHeartbeats 8000000
namespace Formalism.MainNotions.G.CmpJ.PValIntN
theorem _root_.solution (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) (w : D.what₂.places.Pl)
    (H : ∀ β, S.Core e β) (hS : BlockRationalityField) (hfrac : IsFractionRing G.O G.Kf)
    (hR0 : ∀ x, x ∈ intW D.what₂.places w ↔ e x ∈ Set.range (algebraMap G.O G.Kf))
    (L : ∀ β, LatIn S w β) : S.ValIntN e w := by
  intro β
  have hp := (L β).prime
  have hpw := (L β).resChar
  subst hpw
  have : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
  exact valIntAt_of (S := (S.K β).lev) (emb := embT D) (embLL := D.what₂.embLL) (G := S.charts.gat β)
    (e := e) (A := S.loc β) (pos := S.pos) (embV := S.embN β) (yc := (S.K β).y) weylLatticeDescent_holds hfrac (tEL D) (tEL_emb D)
    (intW D.what₂.places w) hR0 (M.lam i) (H β).wt ((H β).toHyp hS).ex
    (fun cl B' => IsLocBasis (D.what₂.places.resChar w)
      (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) (S.lat cl.1)) B')
    (fun cl => exB_of_lat hi (D.what₂.places.resChar w) (S.lat cl.1) ((L β).lat cl))
    (fun a Lt cl g γ κ hg hγ hpt B' hB' v s => by
      exact latO_of (tEL D) (H β).pos_emb
        (fun x => by rw [Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.forms_involution_eq_host_conj, Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.forms_involution_eq_host_conj, Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.host_conj_involutive])
        (H β).std γ hγ B' Lt
        (fun v => by
          rw [hg v]
          exact latW_gen (S.K β).lev (S.loc β) (H β).int hp (L β).siteGood_prime_torsion (L β).alg (L β).base (S.lat cl.1) ((S.K β).y cl)
            ((S.K β).y_lat cl) (le_dual_chart (S.K β) cl) B' hB' a g γ κ hpt v)
        (fun v a b => gramW_gen (S.K β).lev (S.loc β) (H β).int hp (L β).siteGood_prime_torsion (L β).alg
          (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwB_gramN_det D i hi) (S.lat cl.1) ((S.K β).y cl) ((S.K β).y_lat cl) (le_dual_chart (S.K β) cl)
          B' hB' v a b) v s)
    (L β).chi
end Formalism.MainNotions.G.CmpJ.PValIntN

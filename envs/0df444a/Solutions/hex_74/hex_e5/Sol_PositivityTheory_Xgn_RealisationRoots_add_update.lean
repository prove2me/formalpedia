-- Prove2me | solution 1 for PositivityTheory.Xgn.RealisationRoots.add_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:04:01.482097+00:00
-- url     : https://prove2.me/submissions/bfe1bfec-72fa-46f7-81a5-f30a8c34b145

import Mathlib
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_4a.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_RootOfRealisationTelescoping
import Theorems.hex_da.hex_f0.Thm_PositivityTheory_Xgn_RealisationRoots_continuous_log_lift
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_15.hex_7f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_ptsIntegral_eq_mInt__6df43e64201d
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_87.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_germ_of_eqOn
import Theorems.hex_5b.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isPotential_potOf
import Theorems.hex_19.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSectionOn_inv_one
import Theorems.hex_ba.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_inv
import Theorems.hex_3f.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_locDens_cons_congr
import Theorems.hex_fc.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_logNorm_inv_one
import Theorems.hex_48.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mInt_congr
import Theorems.hex_16.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_potOf_cons
import Theorems.hex_ca.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resBridge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.RealisationRoots
open ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)}
namespace PositivityTheory.Xgn.RealisationRoots
theorem _root_.solution (hE : ResExistsStatement) {e : ℕ} (R : AnLogRes P J e) (hP : IsArithVar P (e + 1))
    {L : Fin e → HermLine ι} (hL : ∀ j, IsSmoothHerm (L j)) (j : Fin e) {A B C G : HermLine ι}
    (hA : IsSmoothHerm A) (hB : IsSmoothHerm B) (hC : IsSmoothHerm C) (hG : IsSmoothHerm G) (h0 : G.a = 0)
    (h : ∀ z ∈ mcPts P, A.h z * B.h z = C.h z) :
    ptsIntegral P (pot (Function.update L j C)) (fun z => Real.log (G.h z)) =
      ptsIntegral P (pot (Function.update L j A)) (fun z => Real.log (G.h z)) +
        ptsIntegral P (pot (Function.update L j B)) (fun z => Real.log (G.h z)) := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by have := j.2; omega⟩
  have hg : (fun z => Real.log (G.h z)) = logNorm G.inv 1 := funext fun z => (logNorm_inv_one G z).symm
  have hL' : ∀ i, IsSmoothHerm (j.removeNth L i) := fun i => hL _
  have key : ∀ E : HermLine ι, IsSmoothHerm E →
      ptsIntegral P (pot (Function.update L j E)) (fun z => Real.log (G.h z)) =
        mInt R.A (Fin.cons (potOf R E) fun i => potOf R (j.removeNth L i))
          (fun x => Real.log (G.h (R.lift x x))) := by
    intro E hEs
    have hU : ∀ i, IsSmoothHerm (Function.update L j E i) := by
      intro i
      by_cases hi : i = j
      · subst hi
        rwa [Function.update_self]
      · rw [Function.update_of_ne hi]
        exact hL i
    rw [hg, ptsIntegral_eq_mInt' hE resBridge R hP hU (isSmoothHerm_inv hG) (isSectionOn_inv_one hP.2.1.1 h0),
      ← potOf_cons, ← mIntSymm R.A
        (fun i => potOf R ((Fin.cons E (j.removeNth L) : Fin (n + 1) → HermLine ι) i)) j.cycleRange]
    have hu : Function.update L j E =
        (Fin.cons E (j.removeNth L) : Fin (n + 1) → HermLine ι) ∘ j.cycleRange := by
      rw [Fin.cons_comp_cycleRange, Fin.insertNth_removeNth]
    rw [hu]
    exact mInt_congr _ (fun _ _ _ => rfl) fun x => logNorm_inv_one _ _
  rw [key C hC, key A hA, key B hB]
  have hΦ : ∀ i, IsPotential R.A (potOf R (j.removeNth L i)) := fun i => isPotential_potOf R (hL' i)
  have hPA := isPotential_potOf R hA
  have hPB := isPotential_potOf R hB
  have hc := continuous_log_lift R hG h0
  rw [← mIntAdd R.A _ _ _ hPA hPB hΦ _ (mIntegrableCont _ _ (fun i => Fin.cases hPA hΦ i) _ hc)
    (mIntegrableCont _ _ (fun i => Fin.cases hPB hΦ i) _ hc)]
  refine mInt_congr _ (locDens_cons_congr _ _ fun j y hy => germ_of_eqOn R (fun x z hz => ?_) j y hy)
    fun _ => rfl
  have hm := R.mem x z hz
  show Real.log (C.h (R.lift x z)) = Real.log (A.h (R.lift x z)) + Real.log (B.h (R.lift x z))
  rw [← h _ hm]
  exact Real.log_mul (A.pos _ hm.1).ne' (B.pos _ hm.1).ne'
end PositivityTheory.Xgn.RealisationRoots

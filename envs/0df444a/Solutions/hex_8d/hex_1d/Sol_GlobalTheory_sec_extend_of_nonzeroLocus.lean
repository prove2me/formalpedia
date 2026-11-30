-- Prove2me | solution 1 for GlobalTheory.sec_extend_of_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:32:17.347104+00:00
-- url     : https://prove2.me/submissions/3d3ef31c-f940-4f24-bd9d-61e51dcdd25f

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Theorems.hex_72.hex_9c.Thm_GlobalTheory_mem_wchart_oneTerm
import Theorems.hex_e0.hex_4f.Thm_GlobalTheory_exists_sec_oneTerm
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero
import Theorems.hex_d1.hex_13.Thm_GlobalTheory_LBGerm_mem_secOn_of_germ
import Theorems.hex_5b.hex_e0.Thm_GlobalTheory_exists_pow_mul_powFn_eq_zero
import Theorems.hex_b1.hex_09.Thm_GlobalTheory_exists_sec_eq_pow_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm
namespace GlobalTheory
theorem _root_.solution : ∀ (X : Scheme.{0}) [CompactSpace X] [QuasiSeparatedSpace X] (L : LB X), L.IsLB → ∀ (N : ℕ) (s : H0 L N), (∀ a : Γ(X, nonzeroLocus s), ∃ (m : ℕ) (t : H0 L (N * m)), ∀ (x : X) (j : Fin 1 → L.ι), x ∈ nonzeroLocus s → x ∈ L.U (j 0) → Geo.Tor.gs (𝟙 X) x _ (t.f j) = Geo.Tor.gs (𝟙 X) x _ (s.f j) ^ m * Geo.Tor.gs (𝟙 X) x _ a) ∧ ∀ (n : ℕ) (t : H0 L n), (∀ (x : X) (j : Fin 1 → L.ι), x ∈ nonzeroLocus s → x ∈ L.U (j 0) → Geo.Tor.gs (𝟙 X) x _ (t.f j) = 0) → ∃ m : ℕ, ∀ j : Fin 1 → L.ι, (show Γ(X, LB.wchart L (fun _ : Fin 1 => 𝟙 X) j) from s.f j) ^ m * (show Γ(X, LB.wchart L (fun _ : Fin 1 => 𝟙 X) j) from t.f j) = 0 := by
  intro X _ _ L hL N s
  have hj : ∀ j : Fin 1 → L.ι, ∃ i, j = fun _ => i := fun j =>
    ⟨j 0, funext fun k => congrArg j (Subsingleton.elim _ _)⟩
  have hJ : ∀ j : PUnit.{1} → L.ι, ∃ i, j = fun _ => i := fun j => ⟨j PUnit.unit, rfl⟩
  obtain ⟨s', hl, hs⟩ : ∃ s' : (lbPow L N).Sec, nonzeroLocus s' = nonzeroLocus s ∧
      ∀ (x : X) (i : L.ι), x ∈ L.U i → gs (𝟙 X) x _ (powFn s' fun _ => i) = gs (𝟙 X) x _ (s.f fun _ => i) :=
    exists_sec_oneTerm L (K' := PUnit) rfl s
  refine ⟨fun a => ?_, fun n t ht => ?_⟩
  · obtain ⟨m, hm⟩ := exists_sec_eq_pow_mul (m := 0) hL s' (fun J => resG X (inf_le_left.trans hl.le) a)
      (mem_secOn_of_germ (M := lbPow L 0) _ fun y J J' h hJ hJ' => by
        rw [gm_lbPow_g 0 (𝟙 X) y J J' hJ hJ', pow_zero, Units.val_one, _root_.one_mul]
        exact (gs_res (𝟙 X) y (inf_le_left.trans hl.le) ⟨h, hJ⟩ a).trans
          (gs_res (𝟙 X) y (inf_le_left.trans hl.le) ⟨h, hJ'⟩ a).symm)
    obtain ⟨u, hu⟩ := hm m le_rfl
    obtain ⟨t, -, ht⟩ := exists_sec_oneTerm L (K' := Fin 1) (e' := ((N * m : ℕ) : ℤ)) (by rw [zero_add]) u
    refine ⟨m, t, fun x j hx hxj => ?_⟩
    obtain ⟨i, rfl⟩ := hj j
    have hy : x ∈ nonzeroLocus s' ⊓ powChart L (fun _ => i) := ⟨hl.ge hx, mem_powChart.2 hxj⟩
    have e := congrArg (gs (𝟙 X) x _) (hu fun _ => i)
    rw [gs_res _ x _ hy, gs_mul _ x _ hy, gs_pow _ x _ hy, gs_res _ x _ hy, gs_res _ x _ hy, hs x i hxj] at e
    exact (ht x i hxj).trans e
  · obtain ⟨t', -, ht'⟩ : ∃ t' : (lbPow L n).Sec, nonzeroLocus t' = nonzeroLocus t ∧
        ∀ (x : X) (i : L.ι), x ∈ L.U i → gs (𝟙 X) x _ (powFn t' fun _ => i) = gs (𝟙 X) x _ (t.f fun _ => i) :=
      exists_sec_oneTerm L (K' := PUnit) rfl t
    obtain ⟨m, hm⟩ := exists_pow_mul_powFn_eq_zero hL s' t' fun J => fn_ext fun y hy => by
      obtain ⟨i, rfl⟩ := hJ J
      rw [gs_res _ y _ hy, gs_zero _ y _ hy, ht' y i (mem_powChart.1 hy.2)]
      exact ht y _ (hl.le hy.1) (mem_powChart.1 hy.2)
    refine ⟨m, fun j => fn_ext fun y hy => ?_⟩
    obtain ⟨i, rfl⟩ := hj j
    have hi : y ∈ L.U i := (mem_wchart_oneTerm (j := fun _ : Fin 1 => i) 0).1 hy
    have hp : y ∈ powChart L (fun _ => i) := mem_powChart.2 hi
    have e := congrArg (gs (𝟙 X) y _) (hm fun _ => i)
    rw [gs_mul _ y _ hp, gs_pow _ y _ hp, gs_zero _ y _ hp, hs y i hi, ht' y i hi] at e
    rw [gs_mul _ y _ hy, gs_pow _ y _ hy, gs_zero _ y _ hy]
    exact e
end GlobalTheory

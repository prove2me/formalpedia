-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CupRep.d_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:33:55.222407+00:00
-- url     : https://prove2.me/submissions/ed13e300-4ee8-4495-92a7-af3c5739a331

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_CompanionTheory_CupRep_mem_FC
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_33.hex_d5.Thm_GlobalTheory_CompanionTheory_CocProd_map_map
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupRep
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)
namespace GlobalTheory.CompanionTheory.CupRep
theorem _root_.solution (hF : IsFil Φ Fil) (hc : E.GrConst Fil) (w : Φ.A.obj E.D) {n : ℕ} {H : CH.Cn (CH.modF Φ.A) n}
    (hH : H ∈ FC (Fil ((n + 1 : ℕ) : ℤ)) n) (s : ComposableArrows C (n + 1)) :
    vl (CH.d (CH.modF Φ.A) n H) s * (Φ.A.map (σ _)).hom w -
      vl (CH.d (CH.modF Φ.A) n (fun u => (show Φ.A.obj (u.obj (Fin.last n)) from H u) * (Φ.A.map (σ _)).hom w)) s ∈
      (Fil ((n + 1 + 1 : ℕ) : ℤ)).S _ := by
  have hw : w ∈ (Fil ((0 : ℕ) : ℤ)).S E.D := by
    rw [hF.top _ (by simp)]; trivial
  have e : vl (CH.d (CH.modF Φ.A) n H) s * (Φ.A.map (σ _)).hom w -
      vl (CH.d (CH.modF Φ.A) n (fun u => (show Φ.A.obj (u.obj (Fin.last n)) from H u) * (Φ.A.map (σ _)).hom w)) s =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ((show Φ.A.obj (s.obj (Fin.last (n + 1))) from
        (Φ.A.map (toLast i s)).hom (H (face i s))) *
        ((Φ.A.map (σ _)).hom w - (Φ.A.map (σ _ ≫ toLast i s)).hom w)) := by
    change (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (show Φ.A.obj (s.obj (Fin.last (n + 1))) from
        (Φ.A.map (toLast i s)).hom (H (face i s)))) * (Φ.A.map (σ _)).hom w -
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (show Φ.A.obj (s.obj (Fin.last (n + 1))) from
        (Φ.A.map (toLast i s)).hom ((show Φ.A.obj ((face i s).obj (Fin.last n)) from H (face i s)) *
          (Φ.A.map (σ _)).hom w))) = _
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_map, smul_mul_assoc, ← smul_sub, mul_sub]
  rw [e]
  refine Ideal.sum_mem _ fun i _ => zsmul_mem ?_ _
  have h1 : (show Φ.A.obj (s.obj (Fin.last (n + 1))) from (Φ.A.map (toLast i s)).hom (H (face i s))) ∈
      (Fil ((n + 1 : ℕ) : ℤ)).S _ := (Fil _).map_mem _ (mem_FC.1 hH (face i s))
  have h2 : (Φ.A.map (σ _)).hom w - (Φ.A.map (σ _ ≫ toLast i s)).hom w ∈ (Fil ((1 : ℕ) : ℤ)).S _ := by
    have h := hc 0 (σ (s.obj (Fin.last (n + 1)))) (σ _ ≫ toLast i s) hw
    simpa using h
  exact hF.mul (n + 1) 1 _ h1 h2
end GlobalTheory.CompanionTheory.CupRep

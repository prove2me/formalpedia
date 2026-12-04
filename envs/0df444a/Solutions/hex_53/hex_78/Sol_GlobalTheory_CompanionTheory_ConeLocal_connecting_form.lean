-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.connecting_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:05:59.442308+00:00
-- url     : https://prove2.me/submissions/81c0b171-eaeb-4302-85f4-14cd3e8497f8

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_1c.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorDifferentialRepresentative
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_CompanionTheory_ConeLocal_d_eq_of_rep
import Theorems.hex_a4.hex_9c.Thm_GlobalTheory_CompanionTheory_ConeLocal_form_neg_pow
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_CompanionTheory_ConeLocal_d_form
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_add
import Theorems.hex_67.hex_5b.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_congr
import Theorems.hex_59.hex_70.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_d
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {d : ℕ}
namespace GlobalTheory.CompanionTheory.ConeLocal
theorem _root_.solution {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ} (hF : IsFil Φ Fil) (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil)
    (p : Fin d → Φ.A.obj E.D → Φ.A.obj E.D) (hT : Taylor Fil E p) (n : ℕ) (f : CH.Cn (CH.modF Φ.A) n) (y : Idx n d → Φ.A.obj E.D) (c : CH.H (gr Fil (n : ℤ)) n)
      (x : CH.H (gr Fil ((n : ℤ) + 1)) (n + 1))
      (hf : CrystallineSemistableComparison.Pb.Rep (Fil (n : ℤ)) (Fil ((n : ℤ) + 1)) (fun u => f u) c)
      (hg : CrystallineSemistableComparison.Pb.Rep (Fil (n : ℤ)) (Fil ((n : ℤ) + 1)) (fun u => ∑ I : Idx n d, E.form σ I.1 (y I) u) c)
      (hx : CrystallineSemistableComparison.Pb.Rep (Fil ((n : ℤ) + 1)) (Fil ((n : ℤ) + 1 + 1)) (fun u => CH.d _ n f u) x) :
      CrystallineSemistableComparison.Pb.Rep (Fil ((n : ℤ) + 1)) (Fil ((n : ℤ) + 1 + 1))
        (fun u => ∑ a : Idx n d × Fin d, E.form σ (Fin.snoc (α := fun _ => Fin d) a.1.1 a.2) ((-1) ^ n * p a.2 (y a.1)) u) x := by
  let g : CH.Cn (CH.modF Φ.A) n := fun u => (∑ I : Idx n d, E.form σ I.1 (y I) u : Φ.A.obj (u.obj (Fin.last n)))
  obtain ⟨e, he, hde⟩ := d_eq_of_rep f g hf hg
  have h0 : CrystallineSemistableComparison.Pb.Rep (Fil ((n : ℤ) + 1)) (Fil ((n : ℤ) + 1 + 1)) (fun u => CH.d _ n (-e) u) 0 :=
    rep_d (-e) fun s => (Fil ((n : ℤ) + 1)).S _ |>.neg_mem (he s)
  have h1 := rep_add hx h0
  rw [add_zero] at h1
  refine rep_congr h1 fun s => ?_
  have e1 : CH.d _ n f s + CH.d _ n (-e) s = CH.d _ n g s := by
    rw [hde, map_neg]
    simp
  have e2 : ∀ (a b : Φ.A.obj (s.obj (Fin.last (n + 1)))), (CH.d _ n f s + CH.d _ n (-e) s : (CH.modF Φ.A).obj _) = a →
     a - b ∈ (Fil ((n : ℤ) + 1 + 1)).S _ → (show Φ.A.obj _ from CH.d _ n f s) + (show Φ.A.obj _ from CH.d _ n (-e) s) - b ∈ (Fil ((n : ℤ) + 1 + 1)).S _ := by
    intro a b h h'
    rw [← h] at h'
    exact h'
  refine e2 (∑ I : Idx n d, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (Φ.A.map (toLast i s)).hom (E.form σ I.1 (y I) (face i s))) _ ?_ ?_
  · rw [e1]
    change ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (Φ.A.map (toLast i s)).hom (∑ I : Idx n d, E.form σ I.1 (y I) (face i s)) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.smul_sum]
  · rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun I _ => ?_
    have := d_form hF E σ hc hT I.1 (y I) s
    simpa only [form_neg_pow, Finset.mul_sum] using this
end GlobalTheory.CompanionTheory.ConeLocal

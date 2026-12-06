-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.inAt_cj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:50:18.021476+00:00
-- url     : https://prove2.me/submissions/abee702c-6dda-4077-aa1e-948a91ea65e9

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Theorems.hex_62.hex_6c.Thm_GlobalTheory_LFun_finTens_extZero
import Theorems.hex_66.hex_a4.Thm_GlobalTheory_LFun_infTens_extZero
import Theorems.hex_91.hex_f2.Thm_GlobalTheory_LFun_mem_int_iff
import Theorems.hex_fc.hex_de.Thm_GlobalTheory_LFun_tens_ext
import Theorems.hex_bc.hex_44.Thm_GlobalTheory_LatVacArith_eq_liftV_of_at
import Theorems.hex_95.hex_0a.Thm_GlobalTheory_VacAny_at_mul_right
import Theorems.hex_a1.hex_53.Thm_PositivityTheory_ThKG_Loc_Cone_Id_at_idem
import Theorems.hex_b9.hex_bf.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cj_ne
import Theorems.hex_38.hex_19.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_apply
import Theorems.hex_ac.hex_48.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_idem
import Theorems.hex_a7.hex_5b.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_idem_ne
import Theorems.hex_d6.hex_c2.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_tmul
import Theorems.hex_d6.hex_07.Thm_PositivityTheory_ThKG_Loc_Cone_Id_ev_idem
import Theorems.hex_ed.hex_49.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inAt_iff
import Theorems.hex_d3.hex_e7.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inAt_of_lat
import Theorems.hex_cf.hex_c3.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inf_idem
import Theorems.hex_b6.hex_68.Thm_PositivityTheory_ThKG_Loc_Cone_Id_lat_cj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem lat_of_inAt {𝔞 : FI E} (h0 : 𝔞 ≠ 0) {v : Pl F} {x : AE F E} (hx : InAt 𝔞 v x) : idem F v • x ∈ Lat 𝔞 v := by
  have h1 : (1 : E) ∈ 𝔞 * 𝔞⁻¹ := by rw [mul_inv_cancel₀ h0]; exact FractionalIdeal.one_mem_one _
  have key : idem F v • (((1 : AF F) ⊗ₜ[F] (1 : E)) * x) ∈ Lat 𝔞 v := by
    refine FractionalIdeal.mul_induction_on (C := fun r => idem F v • (((1 : AF F) ⊗ₜ[F] r) * x) ∈ Lat 𝔞 v) h1 ?_ ?_
    · intro s hs t ht
      set y := idem F v • (((1 : AF F) ⊗ₜ[F] t) * x) with hy
      have hint := (mem_int_iff (finTens F E y)).2 fun P => by
        rw [← cp_apply]
        by_cases hP : P.under (𝓞 F) = v
        · rw [hy, cp_idem hP, map_mul, cp_tmul, map_one, map_one, one_mul, map_mul, valued_algebraMap]
          have a1 := (mem_iff_valuation_le (inv_ne_zero h0) t).1 ht P
          rw [FractionalIdeal.count_inv, neg_neg] at a1
          refine (mul_le_mul' a1 (inAt_iff.1 hx P hP)).trans ?_
          rw [← exp_add]; simp
        · rw [hy, cp_idem_ne hP]; simp
      have e1 : extZero F E (finTens F E y) = y :=
        tens_ext (by rw [infTens_extZero, hy, inf_idem]) (finTens_extZero _)
      have h2 : ∀ y' ∈ AddSubgroup.closure {y : Af F ⊗[F] E | ∃ a ∈ Formalism.MainNotions.StandardLattice.intAf F, ∃ x : 𝓞 E, y = a ⊗ₜ[F] (x : E)},
          idem F v • (((1 : AF F) ⊗ₜ[F] s) * extZero F E y') ∈ Lat 𝔞 v := fun y' hy' => by
        induction hy' using AddSubgroup.closure_induction with
        | mem z hz =>
          obtain ⟨a, ha, o, rfl⟩ := hz
          refine AddSubgroup.subset_closure ⟨idem F v * pairA F 0 a,
            GlobalTheory.VacAny.at_mul_right (at_idem v) _, ?_, s * o, ?_, ?_⟩
          · rw [map_mul, ev_idem, one_mul]; exact ha v
          · rw [mul_comm]; exact 𝔞.val.smul_mem o hs
          · change idem F v • (((1 : AF F) ⊗ₜ[F] s) * (pairA F 0 a ⊗ₜ[F] (o : E))) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
        | zero => rw [map_zero, mul_zero, smul_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [map_add, mul_add, smul_add]; exact add_mem hx hy
        | neg x _ hx => rw [map_neg, mul_neg, smul_neg]; exact neg_mem hx
      have h3 := h2 _ hint
      rw [e1, hy, mul_smul_comm, smul_smul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h3
      have hi : idem F v * idem F v = idem F v := (GlobalTheory.LatVacArith.eq_liftV_of_at (at_idem v)).symm
      rwa [hi] at h3
    · intro a b ha hb
      rw [TensorProduct.tmul_add, add_mul, smul_add]; exact add_mem ha hb
  rwa [show ((1 : AF F) ⊗ₜ[F] (1 : E)) = 1 from rfl, one_mul] at key
end PositivityTheory.ThKG.Loc.Cone.Id
end
end
section
noncomputable section
namespace PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem lat_iff {𝔞 : FI E} (h0 : 𝔞 ≠ 0) {v : Pl F} {x : AE F E} : idem F v • x ∈ Lat 𝔞 v ↔ InAt 𝔞 v x :=
  ⟨fun h => inAt_iff.2 fun w hw => cp_idem hw x ▸ inAt_iff.1 (inAt_of_lat h0 h) w hw, lat_of_inAt h0⟩
end PositivityTheory.ThKG.Loc.Cone.Id
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (hσ : ∀ x, σ (σ x) = x)
theorem solution {𝔞 : FI E} (h0 : 𝔞 ≠ 0) {v : Pl F} {x : AE F E} (h : InAt 𝔞 v x) : InAt (cj hσ 𝔞) v (cA σ x) := by
  have := lat_cj hσ (lat_of_inAt h0 h)
  rw [map_smul] at this
  exact (lat_iff (cj_ne hσ h0)).1 this

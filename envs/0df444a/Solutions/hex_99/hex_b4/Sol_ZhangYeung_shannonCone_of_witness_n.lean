-- Prove2me | solution 1 for ZhangYeung.shannonCone_of_witness_n
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:57:33.38389+00:00
-- url     : https://prove2.me/submissions/346230a7-5f45-416f-80b6-3a8d6c7e3937

module
public import Definitions.hex_4c.hex_8b.Def_LeanPool_ZhangYeungInequality_EntropyRegion
public import Definitions.hex_c8.hex_43.Def_LeanPool_ZhangYeungInequality_Theorem3
public import Definitions.hex_a5.hex_bf.Def_LeanPool_ZhangYeungInequality_Theorem4
public import Theorems.hex_50.hex_5a.Thm_ZhangYeung_shannonCone_of_witness
public import Theorems.hex_80.hex_4a.Thm_MeasureTheory_Measure_pi_eval_preimage
public import Theorems.hex_21.hex_a4.Thm_MeasureTheory_Measure_pi_pi_set
public import Theorems.hex_c1.hex_8e.Thm_P2M_MeasureTheory_Measure_dirac_real_apply__5ab26a8900c7
public import Theorems.hex_f5.hex_44.Thm_ProbabilityTheory_Kernel_entropy_compProd_deterministic
public import Theorems.hex_9e.hex_57.Thm_ProbabilityTheory_Kernel_entropy_const
public import Theorems.hex_8c.hex_45.Thm_ProbabilityTheory_Kernel_entropy_deterministic
public import Theorems.hex_f5.hex_22.Thm_ProbabilityTheory_Kernel_entropy_prod
public import Theorems.hex_d5.hex_97.Thm_ProbabilityTheory_Kernel_entropy_prodMkLeft
public import Theorems.hex_a2.hex_76.Thm_ProbabilityTheory_Kernel_entropy_prodMkRight
public import Theorems.hex_d9.hex_a8.Thm_ProbabilityTheory_Kernel_entropy_zero_kernel
public import Theorems.hex_fd.hex_3d.Thm_ProbabilityTheory_Kernel_entropy_zero_measure
public import Theorems.hex_aa.hex_45.Thm_ProbabilityTheory_Kernel_swapRight_deleteMiddle_reverse
public import Theorems.hex_06.hex_05.Thm_ProbabilityTheory_Kernel_swapRight_deleteRight_reverse
public import Theorems.hex_5a.hex_86.Thm_ProbabilityTheory_Kernel_swapRight_snd_reverse
public import Theorems.hex_7c.hex_2a.Thm_ProbabilityTheory_identDistrib_id
public import Theorems.hex_c0.hex_23.Thm_ProbabilityTheory_indepFun_zero_measure
public import Theorems.hex_e8.hex_82.Thm_prod_eq
attribute [local simp] MeasureTheory.Measure.pi_eval_preimage
attribute [local simp] MeasureTheory.Measure.pi_pi_set
attribute [local simp] P2M_MeasureTheory_Measure_dirac_real_apply__5ab26a8900c7
attribute [local simp] ProbabilityTheory.Kernel.entropy_compProd_deterministic
attribute [local simp] ProbabilityTheory.Kernel.entropy_const
attribute [local simp] ProbabilityTheory.Kernel.entropy_deterministic
attribute [local simp] ProbabilityTheory.Kernel.entropy_prod
attribute [local simp] ProbabilityTheory.Kernel.entropy_prodMkLeft
attribute [local simp] ProbabilityTheory.Kernel.entropy_prodMkRight
attribute [local simp] ProbabilityTheory.Kernel.entropy_zero_kernel
attribute [local simp] ProbabilityTheory.Kernel.entropy_zero_measure
attribute [local simp] ProbabilityTheory.Kernel.swapRight_deleteMiddle_reverse
attribute [local simp] ProbabilityTheory.Kernel.swapRight_deleteRight_reverse
attribute [local simp] ProbabilityTheory.Kernel.swapRight_snd_reverse
attribute [local simp] ProbabilityTheory.identDistrib_id
attribute [local simp] ProbabilityTheory.indepFun_zero_measure
attribute [local simp] prod_eq



set_option autoImplicit true
@[expose] public section
public section
open ZhangYeung
open MeasureTheory ProbabilityTheory
open scoped Topology ZhangYeungPFR
universe u
namespace ZhangYeung
namespace _root_.ZhangYeung
theorem _root_.solution {n : ℕ} (hn : 4 ≤ n) :
    shannonConeN (FWitnessN hn) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [FWitnessN] using shannonCone_of_witness.1
  · intro α β hαβ
    simpa [FWitnessN] using shannonCone_of_witness.2.1 _ _
      (Finset.monotone_preimage (Fin.castLE_injective hn) hαβ)
  · intro α β
    have h_inter :
        α.preimage (Fin.castLE hn) (Fin.castLE_injective hn).injOn ∩
            β.preimage (Fin.castLE hn) (Fin.castLE_injective hn).injOn =
          (α ∩ β).preimage (Fin.castLE hn) (Fin.castLE_injective hn).injOn := by
      ext i
      simp [Finset.mem_preimage]
    rw [FWitnessN, FWitnessN, FWitnessN, FWitnessN]
    rw [Finset.preimage_union, ← h_inter]
    exact shannonCone_of_witness.2.2
      (α.preimage (Fin.castLE hn) (Fin.castLE_injective hn).injOn)
      (β.preimage (Fin.castLE hn) (Fin.castLE_injective hn).injOn)
end _root_.ZhangYeung
end ZhangYeung

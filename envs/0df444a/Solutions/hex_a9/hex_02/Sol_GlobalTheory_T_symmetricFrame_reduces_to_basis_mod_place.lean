-- Prove2me | solution 1 for GlobalTheory.T.symmetricFrame_reduces_to_basis_mod_place
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:43.147669+00:00
-- url     : https://prove2.me/submissions/c1b7c190-9697-4757-b5de-0cec07e3a344

import Mathlib
import Definitions.hex_5b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameReducesToBasisModPlace
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemUnipSymBc
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameReducesToBasisModPlaceStatement
import Theorems.hex_e9.hex_59.Thm_Formalism_L2_SG_Pf_KppFrameW_exists_lifts
import Theorems.hex_c6.hex_d7.Thm_Formalism_L2_SG_Pf_KppFrameW_gram_lift
import Theorems.hex_33.hex_af.Thm_Formalism_L2_SG_Pf_KppFrameW_isRedBasis_of_gram
import Theorems.hex_b6.hex_60.Thm_Formalism_L2_SG_Pf_KppFrameW_rep_comp
import Theorems.hex_31.hex_6e.Thm_Formalism_L2_SG_Pf_KppFrameW_rep_exists
import Theorems.hex_b9.hex_d1.Thm_Formalism_L2_SG_Pf_KppFrameW_rep_self
import Theorems.hex_0b.hex_ab.Thm_Formalism_L2_SG_Pf_KppFrameW_rep_unique
import Theorems.hex_51.hex_77.Thm_Formalism_L2_SG_Pf_KppRedW_Wq_smul
import Theorems.hex_58.hex_eb.Thm_Formalism_L2_SG_Pf_KppRedW_congW_exists
import Theorems.hex_c4.hex_19.Thm_Formalism_L2_SG_Pf_KppRedW_congW_mul
import Theorems.hex_3a.hex_d3.Thm_Formalism_L2_SG_Pf_KppRedW_congW_unique
import Theorems.hex_ba.hex_fc.Thm_Formalism_L2_SG_Pf_KppRedW_congW_zero_of
import Theorems.hex_ec.hex_04.Thm_Formalism_L2_SG_Pf_RowDictPf_card_res_host
import Theorems.hex_ef.hex_91.Thm_Formalism_L2_SG_Pf_RowDictPf_card_wB
import Theorems.hex_5c.hex_66.Thm_Formalism_L2_SG_Pf_RowDictPf_wLat_eq
import Theorems.hex_3a.hex_d4.Thm_GlobalTheory_Mem_SymFrameRed_congW_eq_mem
import Theorems.hex_3e.hex_77.Thm_GlobalTheory_Mem_SymFrameRed_ew_at
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_Mem_SymFrameRed_flagV_mem
import Theorems.hex_c4.hex_0b.Thm_GlobalTheory_Mem_SymFrameRed_gram_flagV
import Theorems.hex_d0.hex_0e.Thm_GlobalTheory_Mem_SymFrameRed_hhat_neg
import Theorems.hex_f8.hex_ae.Thm_GlobalTheory_Mem_SymFrameRed_mL_le
import Theorems.hex_3d.hex_ee.Thm_GlobalTheory_Mem_SymFrameRed_r_eq
import Theorems.hex_ad.hex_7b.Thm_GlobalTheory_Mem_SymFrameRed_scal_of_vec
import Theorems.hex_04.hex_4d.Thm_GlobalTheory_Mem_SymFrameRed_sg_ite
import Theorems.hex_71.hex_c8.Thm_GlobalTheory_Mem_SymFrameRed_sw0
import Theorems.hex_4a.hex_d8.Thm_GlobalTheory_Mem_SymFrameRed_wLf_eq
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Mem_SymFrameRed_zmod_Wq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace PIW.AdelClassFin
open Formalism.MainNotions.S PI.AdelClassFin NumberField
open scoped TensorProduct Matrix
end PIW.AdelClassFin
end
end
section
noncomputable section
namespace PIW.AdelClassFin
open Formalism.MainNotions.S PI.AdelClassFin NumberField
open scoped TensorProduct Matrix
end PIW.AdelClassFin
end
end
section
noncomputable section
namespace PIW.AdelClassFin
open Formalism.MainNotions.S PI.AdelClassFin NumberField
open scoped TensorProduct Matrix
end PIW.AdelClassFin
end
end
section
noncomputable section
namespace PIW.AdelClassFin
open Formalism.MainNotions.S PI.AdelClassFin NumberField
open scoped TensorProduct Matrix
end PIW.AdelClassFin
end
end
section
noncomputable section
namespace PIW.AdelClassFin
open Formalism.MainNotions.S PI.AdelClassFin NumberField
open scoped TensorProduct Matrix
end PIW.AdelClassFin
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.SymFrameRed
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.KppFrameW
variable {D : D7}
theorem ew_not (X : HidaSetting D) (kv : Σ k : Fin 2, D.nd.PlG k)
    (hE : ¬ GlobalTheory.Mem.SymFrame.EwAt X (D.naut.plGw kv.1 kv.2)) :
    1 - sg X.B.I X.ew ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
  have hp := D.host.g_prime kv.1
  have hcard : Nat.card (𝓞 X.B.I.E ⧸ (wB X (D.naut.plGw kv.1 kv.2)).asIdeal) = D.host.g kv.1 := by
    rw [card_wB, card_res_host]
  have hn : 0 < X.B.I.n := by rw [X.n_eq, r_eq]; omega
  haveI : Fact (D.host.g kv.1).Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := congW_exists hp hcard X.ew_int
  have hmm := congW_mul X.ew_int hm hm
  rw [X.ew_idem] at hmm
  have hm2 : m = m * m := congW_unique hp hcard hn hm hmm
  have h01 : m = 0 ∨ m = 1 := by
    have : m * (m - 1) = 0 := by rw [mul_sub, mul_one, ← hm2, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  rcases h01 with rfl | rfl
  · have hew : X.ew ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
      have := congW_eq_mem hp hcard hm (congW_zero_of (zero_mem _))
      simpa using this
    have hint : 1 - X.ew - sg X.B.I X.ew ∈ IntAf X.B.I.F X.B.I.E :=
      sub_mem (sub_mem (one_mem _) X.ew_int) (DictLat.sigR_int X.B.I X.ew_int)
    have hfull := scal_of_vec X kv hint (mL_le X kv (X.ew_full _ X.vectorsInLattice.2.1))
    have e : 1 - sg X.B.I X.ew = (1 - X.ew - sg X.B.I X.ew) + X.ew := by ring
    rw [e]
    exact add_mem hfull hew
  · exfalso
    apply hE
    intro y hy
    have h1 : X.ew - 1 ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) :=
      congW_eq_mem hp hcard hm ⟨1, by simp, by simp⟩
    have h2 : 1 - X.ew ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
      rw [← neg_sub]; exact neg_mem h1
    rw [wLf_eq]
    exact Wq_smul h2 hy
end GlobalTheory.Mem.SymFrameRed
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.KppRedW
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst)
theorem sg_sg (x : I.E ⊗[I.F] Af I.F) : sg I (sg I x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul e b =>
    show (I.cm.sig (I.cm.sig e)) ⊗ₜ[I.F] b = e ⊗ₜ[I.F] b
    have : I.cm.sig (I.cm.sig e) = e := star_star e
    rw [this]
end Formalism.L2.SG.Pf.KppRedW
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.KppRedW
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst)
theorem hhat_conj (x y : Fin I.n → I.E ⊗[I.F] Af I.F) : sg I (hhat I x y) = hhat I y x := by
  have hJ : ∀ i j, sg I ((I.J.map (Formalism.UG.inclE (F := I.F) (Af I.F))) i j) =
      (I.J.map (Formalism.UG.inclE (F := I.F) (Af I.F))) j i := by
    intro i j
    simp only [Matrix.map_apply]
    rw [DictLat.sigR_inclE]
    congr 1
    have := congrFun (congrFun I.J_herm j) i
    rw [← starRingEnd_apply]
    simpa [Formalism.UG.cT] using this
  unfold hhat Formalism.UG.hform
  simp only [map_sum, map_mul, sg_sg, hJ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
end Formalism.L2.SG.Pf.KppRedW
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.KppRedW
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst)
theorem sg_natCast (m : ℕ) : sg I (m : I.E ⊗[I.F] Af I.F) = m := map_natCast _ m
end Formalism.L2.SG.Pf.KppRedW
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.SymFrameRed
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.KppFrameW
variable {D : D7}
theorem zmod_sg (X : HidaSetting D) {c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} (hc : ZMod' X.B.I X.B.g c) :
    ZMod' X.B.I X.B.g (sg X.B.I c) := by
  obtain ⟨t, ht, rfl⟩ := hc
  exact ⟨sg X.B.I t, DictLat.sigR_int X.B.I ht, by rw [map_mul, sg_natCast]⟩
end GlobalTheory.Mem.SymFrameRed
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.SymFrameRed
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.KppFrameW
variable {D : D7}
theorem sw (X : HidaSetting D) (kv : Σ k : Fin 2, D.nd.PlG k) {x y : VA X.B.I} {d : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F}
    (h : ZMod' X.B.I X.B.g (hA X.B.I x y - d)) :
    hhat X.B.I y x - sg X.B.I d ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
  have h1 := zmod_Wq X kv (zmod_sg X h)
  have e : sg X.B.I (hA X.B.I x y) = hhat X.B.I y x := hhat_conj X.B.I x y
  rwa [map_sub, e] at h1
end GlobalTheory.Mem.SymFrameRed
end
end
section
noncomputable section
namespace PIW.AdelClassFin
open Formalism.MainNotions.S PI.AdelClassFin NumberField
open scoped TensorProduct Matrix
end PIW.AdelClassFin
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.SymFrameRed
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.KppFrameW
variable {D : D7}
theorem main_kv (X : HidaSetting D) (b : Fin D.R.r → Fin X.B.I.n → X.B.I.E) (kv : Σ k : Fin 2, D.nd.PlG k)
    (hb : IsRedBasis X (D.naut.plGw kv.1 kv.2) b) (π : Equiv.Perm (Fin D.R.r)) :
    ∃ P : GL (Fin D.R.r) (ZMod (D.host.g kv.1)), ∀ j,
      GlobalTheory.Mem.SymFrame.symVec X (D.naut.plGw kv.1 kv.2) (π.symm j) -
        ∑ i, ((((P : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) i j).val : ℕ) :
          X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • incl X.B.I (b i) ∈ wLf X (D.naut.plGw kv.1 kv.2) := by
  have hp := D.host.g_prime kv.1
  have hcard : Nat.card (𝓞 X.B.I.E ⧸ (wB X (D.naut.plGw kv.1 kv.2)).asIdeal) = D.host.g kv.1 := by
    rw [card_wB, card_res_host]
  haveI : NeZero (D.host.g kv.1) := ⟨hp.ne_zero⟩
  have hm : D.R.r = X.B.I.n := X.n_eq.symm
  have hb0 : IsRedBasis0 X.B.I (wB X (D.naut.plGw kv.1 kv.2)) b := by
    have h := hb
    unfold IsRedBasis at h
    rw [wLat_eq] at h
    exact h

  have fam : ∀ x, ((∃ i, x = X.bw i) ∨ (∃ i, x = X.bwd i)) → ZMod' X.B.I X.B.g (hA X.B.I X.z0 x) ∧
      ∀ a, ZMod' X.B.I X.B.g (hA X.B.I (X.e0 a) x) ∧ ZMod' X.B.I X.B.g (hA X.B.I (X.f0 a) x) := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(X.weightVectorsIntegral i).1, fun a => ⟨((X.weightVectorsIntegral i).2.2 a).1, ((X.weightVectorsIntegral i).2.2 a).2.1⟩⟩
    · exact ⟨(X.weightVectorsIntegral i).2.1, fun a => ⟨((X.weightVectorsIntegral i).2.2 a).2.2.1, ((X.weightVectorsIntegral i).2.2 a).2.2.2⟩⟩
  have hε : ∀ j, (∃ i, GlobalTheory.Mem.SymFrame.epsW X (D.naut.plGw kv.1 kv.2) j = X.bw i) ∨
      (∃ i, GlobalTheory.Mem.SymFrame.epsW X (D.naut.plGw kv.1 kv.2) j = X.bwd i) := by
    intro j
    unfold GlobalTheory.Mem.SymFrame.epsW
    split_ifs
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hεd : ∀ j, (∃ i, epsD X (D.naut.plGw kv.1 kv.2) j = X.bw i) ∨
      (∃ i, epsD X (D.naut.plGw kv.1 kv.2) j = X.bwd i) := by
    intro j
    unfold epsD
    split_ifs
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
  have hbb : ∀ i j, hhat X.B.I (epsD X (D.naut.plGw kv.1 kv.2) i) (GlobalTheory.Mem.SymFrame.epsW X (D.naut.plGw kv.1 kv.2) j) -
      (if i = j then 1 else 0) ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
    intro i j
    by_cases hE : GlobalTheory.Mem.SymFrame.EwAt X (D.naut.plGw kv.1 kv.2)
    · simp only [epsD, GlobalTheory.Mem.SymFrame.epsW, if_pos hE]
      have h1 := zmod_Wq X kv (X.bw_dual i j)
      have h2 : (if i = j then X.ew - 1 else 0) ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
        split_ifs
        · rw [← neg_sub]; exact neg_mem (ew_at X kv hE)
        · exact zero_mem _
      have e : hhat X.B.I (X.bwd i) (X.bw j) - (if i = j then 1 else 0) =
          (hA X.B.I (X.bwd i) (X.bw j) - if i = j then X.ew else 0) + (if i = j then X.ew - 1 else 0) := by
        show _ = (hhat X.B.I (X.bwd i) (X.bw j) - if i = j then X.ew else 0) + (if i = j then X.ew - 1 else 0)
        split_ifs <;> ring
      rw [e]
      exact add_mem h1 h2
    · simp only [epsD, GlobalTheory.Mem.SymFrame.epsW, if_neg hE]
      have h1 := sw X kv (X.bw_dual (Fin.rev j) (Fin.rev i))
      have h2 : (if i = j then sg X.B.I X.ew - 1 else 0) ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
        split_ifs
        · rw [← neg_sub]; exact neg_mem (ew_not X kv hE)
        · exact zero_mem _
      have e : hhat X.B.I (X.bw (Fin.rev i)) (X.bwd (Fin.rev j)) - (if i = j then 1 else 0) =
          (hhat X.B.I (X.bw (Fin.rev i)) (X.bwd (Fin.rev j)) -
            sg X.B.I (if Fin.rev j = Fin.rev i then X.ew else 0)) + (if i = j then sg X.B.I X.ew - 1 else 0) := by
        by_cases h : i = j
        · subst h; simp only [if_true]; ring
        · have h' : ¬ Fin.rev j = Fin.rev i := fun h' => h (Fin.rev_injective h').symm
          simp only [h, h', if_false, map_zero, sub_zero, add_zero]
      rw [e]
      exact add_mem h1 h2

  let fr : Fin D.R.r → VA X.B.I := fun j => GlobalTheory.Mem.SymFrame.symVec X (D.naut.plGw kv.1 kv.2) (π.symm j)
  let frd : Fin D.R.r → VA X.B.I := fun i =>
    GlobalTheory.SeeConjRead.flagV D.R.rS D.R.k D.R.r X.f0 X.e0 (epsD X (D.naut.plGw kv.1 kv.2)) (-X.z0) (π.symm i)
  have hbwL : ∀ x, ((∃ i, x = X.bw i) ∨ (∃ i, x = X.bwd i)) → x ∈ X.B.I.Lf := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (X.vectorsInLattice.2.2 i).1
    · exact (X.vectorsInLattice.2.2 i).2
  have hfr : ∀ j, fr j ∈ X.B.I.Lf := fun j =>
    flagV_mem (· ∈ X.B.I.Lf) (zero_mem _) (fun a => (X.vectorsInLattice.1 a).1) (fun a => (X.vectorsInLattice.1 a).2)
      (fun i => hbwL _ (hε i)) X.vectorsInLattice.2.1 _
  have hfrd : ∀ i, frd i ∈ X.B.I.Lf := fun j =>
    flagV_mem (· ∈ X.B.I.Lf) (zero_mem _) (fun a => (X.vectorsInLattice.1 a).2) (fun a => (X.vectorsInLattice.1 a).1)
      (fun i => hbwL _ (hεd i)) (neg_mem X.vectorsInLattice.2.1) _
  have hG : GramW (wB X (D.naut.plGw kv.1 kv.2)) fr frd := by
    intro i j
    have := gram_flagV (Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2))).toAddSubgroup (hhat X.B.I) (r_eq D)
      X.e0 X.f0 X.f0 X.e0 (GlobalTheory.Mem.SymFrame.epsW X (D.naut.plGw kv.1 kv.2)) (epsD X (D.naut.plGw kv.1 kv.2))
      X.z0 (-X.z0)
      (fun a c => by
        have h := sw X kv (X.gramIntegral c a).2.2
        rw [sg_ite, map_one] at h
        simpa only [@eq_comm _ c a, Submodule.mem_toAddSubgroup] using h)
      (fun a j => zmod_Wq X kv ((fam _ (hε j)).2 a).2)
      (fun a => zmod_Wq X kv ((X.formsAtZero.2 a).2))
      (fun a c => zmod_Wq X kv (X.gramIntegral a c).2.1)
      (fun i c => sw0 X kv ((fam _ (hεd i)).2 c).1)
      hbb
      (fun i => sw0 X kv (fam _ (hεd i)).1)
      (fun i c => sw0 X kv ((fam _ (hεd i)).2 c).2)
      (fun c => by
        show hhat X.B.I (-X.z0) (X.e0 c) ∈ _
        rw [hhat_neg]; exact neg_mem (sw0 X kv (X.formsAtZero.2 c).1))
      (fun j => by
        show hhat X.B.I (-X.z0) _ ∈ _
        rw [hhat_neg]; exact neg_mem (zmod_Wq X kv (fam _ (hε j)).1))
      (by
        show hhat X.B.I (-X.z0) X.z0 - 1 ∈ _
        rw [hhat_neg, show -hhat X.B.I X.z0 X.z0 - 1 = -(hhat X.B.I X.z0 X.z0 + 1) by ring]
        exact neg_mem (zmod_Wq X kv X.formsAtZero.1))
      (fun c => by
        show hhat X.B.I (-X.z0) (X.f0 c) ∈ _
        rw [hhat_neg]; exact neg_mem (sw0 X kv (X.formsAtZero.2 c).2))
      (fun a c => zmod_Wq X kv (X.gramIntegral a c).1)
      (fun a j => zmod_Wq X kv ((fam _ (hε j)).2 a).1)
      (fun a => zmod_Wq X kv ((X.formsAtZero.2 a).1))
      (fun a c => zmod_Wq X kv (X.gramIntegral a c).2.2)
      (π.symm i) (π.symm j)
    simp only [Equiv.apply_eq_iff_eq, Submodule.mem_toAddSubgroup] at this
    exact this
  obtain ⟨c, hc⟩ := exists_lifts hp hcard hfr
  have hcL : ∀ j, c j ∈ X.B.I.L := fun j => (hc j).1
  have hcq : ∀ j, fr j - iv X.B.I (c j) ∈ Lq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := fun j => (hc j).2
  have hG' := gram_lift hfrd hG hcq
  have hcB : IsRedBasis0 X.B.I (wB X (D.naut.plGw kv.1 kv.2)) c := isRedBasis_of_gram hp hcard hm hfrd hcL hG'
  choose Pc hPc using fun j => rep_exists hp hcard hb0 (hfr j)
  choose Qc hQc using fun j => rep_exists hp hcard hcB (DictLat.iv_mem X.B.I (hb0.1 j))
  let P : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)) := Matrix.of fun k j => Pc j k
  let Q : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)) := Matrix.of fun k j => Qc j k
  have hP : ∀ j, RepV (wB X (D.naut.plGw kv.1 kv.2)) (D.host.g kv.1) (fun k => iv X.B.I (b k)) (iv X.B.I (c j))
      (fun k => P k j) := by
    intro j
    have h1 := hPc j
    unfold RepV at h1 ⊢
    have := sub_mem h1 (hcq j)
    convert this using 1
    simp only [P, Matrix.of_apply]
    abel
  have hQ : ∀ j, RepV (wB X (D.naut.plGw kv.1 kv.2)) (D.host.g kv.1) (fun k => iv X.B.I (c k)) (iv X.B.I (b j))
      (fun k => Q k j) := hQc
  have hPQ : P * Q = 1 := by
    ext i j
    have h1 := rep_comp hp hcard hb0.1 (hQ j) hP
    have h2 := rep_self (w := wB X (D.naut.plGw kv.1 kv.2)) hp (fun k => iv X.B.I (b k)) j
    have := rep_unique hp hcard hm hb0 h1 h2
    have := congrFun this i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have hQP : Q * P = 1 := (Matrix.mul_eq_one_comm_of_card_eq (Fin D.R.r) (Fin D.R.r) _ rfl).mp hPQ
  refine ⟨⟨P, Q, hPQ, hQP⟩, fun j => ?_⟩
  rw [wLf_eq]
  exact hPc j
end GlobalTheory.Mem.SymFrameRed
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.SymFrameRed
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.KppFrameW
variable {D : D7}
theorem symVec_red : ∀ (D : D7) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), (∀ x : X.B.I.E, HEq (X.ιE x) x) → ∀ (b : (Σ k : Fin 2, D.nd.PlG k) → Fin D.R.r → Fin X.B.I.n → X.B.I.E), (∀ kv : (Σ k : Fin 2, D.nd.PlG k), IsRedBasis X (D.naut.plGw kv.1 kv.2) (b kv)) → (∀ kv : (Σ k : Fin 2, D.nd.PlG k), ((D.host.g kv.1 : ℕ) : 𝓞 D.host.E) ∈ (D.naut.plGw kv.1 kv.2).asIdeal) → ∀ π : Equiv.Perm (Fin D.R.r), ∃ P : G0g D.nd, ∀ (kv : (Σ k : Fin 2, D.nd.PlG k)) (j : Fin D.R.r), GlobalTheory.Mem.SymFrame.symVec X (D.naut.plGw kv.1 kv.2) (π.symm j) - ∑ i, ((((((P kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)))) i j).val : ℕ) : X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F) • incl X.B.I (b kv i) ∈ wLf X (D.naut.plGw kv.1 kv.2) := by
  intro D X _ _ b hb _ π
  choose P hP using fun kv => main_kv X (b kv) kv (hb kv) π
  exact ⟨P, fun kv j => hP kv j⟩
end GlobalTheory.Mem.SymFrameRed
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), (∀ x : X.B.I.E, HEq (X.ιE x) x) → ∀ (b : (Σ k : Fin 2, D.nd.PlG k) → Fin D.R.r → Fin X.B.I.n → X.B.I.E), (∀ kv : (Σ k : Fin 2, D.nd.PlG k), IsRedBasis X (D.naut.plGw kv.1 kv.2) (b kv)) → (∀ kv : (Σ k : Fin 2, D.nd.PlG k), ((D.host.g kv.1 : ℕ) : 𝓞 D.host.E) ∈ (D.naut.plGw kv.1 kv.2).asIdeal) → ∀ π : Equiv.Perm (Fin D.R.r), ∃ P : G0g D.nd, ∀ (kv : (Σ k : Fin 2, D.nd.PlG k)) (j : Fin D.R.r), GlobalTheory.Mem.SymFrame.symVec X (D.naut.plGw kv.1 kv.2) (π.symm j) - ∑ i, ((((((P kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)))) i j).val : ℕ) : X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F) • incl X.B.I (b kv i) ∈ wLf X (D.naut.plGw kv.1 kv.2) := by
  first | exact @GlobalTheory.Mem.SymFrameRed.symVec_red | exact GlobalTheory.Mem.SymFrameRed.symVec_red | (intros; apply GlobalTheory.Mem.SymFrameRed.symVec_red <;> assumption)

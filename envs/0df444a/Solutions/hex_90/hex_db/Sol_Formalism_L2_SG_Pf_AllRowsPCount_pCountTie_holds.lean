-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.pCountTie_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:29:38.899634+00:00
-- url     : https://prove2.me/submissions/d5daac35-fdff-4420-b8d0-1fc8ea46d081

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Theorems.hex_e3.hex_e6.Thm_Formalism_L2_SG_AllRowsOf_levelSubgroup_unipotent_mod
import Theorems.hex_37.hex_94.Thm_Formalism_L2_SG_AllRowsOf_unipMod_mul_Kg
import Theorems.hex_99.hex_62.Thm_Formalism_L2_SG_Pf_AllRowsAdd_hS_X
import Theorems.hex_fd.hex_88.Thm_Formalism_L2_SG_Pf_AllRowsES_ES_idem
import Theorems.hex_bb.hex_0d.Thm_Formalism_L2_SG_Pf_AllRowsEtOne_Ehat_eq
import Theorems.hex_71.hex_c3.Thm_Formalism_L2_SG_Pf_AllRowsFin_biInv_eT
import Theorems.hex_f1.hex_f4.Thm_Formalism_L2_SG_Pf_AllRowsFin_rho_sec
import Theorems.hex_18.hex_9e.Thm_Formalism_L2_SG_Pf_AllRowsFin_val_hat
import Theorems.hex_6e.hex_9c.Thm_Formalism_L2_SG_Pf_AllRowsGA_central_of_class
import Theorems.hex_8f.hex_b9.Thm_Formalism_L2_SG_Pf_AllRowsKpp_jPred_one
import Theorems.hex_f7.hex_bb.Thm_Formalism_L2_SG_Pf_AllRowsKpp_kppShape_of_fwd
import Theorems.hex_df.hex_82.Thm_Formalism_L2_SG_Pf_AllRowsPCount_ES_supp
import Theorems.hex_2c.hex_49.Thm_Formalism_L2_SG_Pf_AllRowsPCount_Ep_supp
import Theorems.hex_a2.hex_b0.Thm_Formalism_L2_SG_Pf_AllRowsPCount_Kg_eq
import Theorems.hex_4b.hex_8f.Thm_Formalism_L2_SG_Pf_AllRowsPCount_charIdem_Ep
import Theorems.hex_6e.hex_2e.Thm_Formalism_L2_SG_Pf_AllRowsPCount_mul_supp
import Theorems.hex_58.hex_c7.Thm_Formalism_L2_SG_Pf_AllRowsPCount_res_Ep_coeff
import Theorems.hex_2c.hex_53.Thm_Formalism_L2_SG_Pf_AllRowsPCount_res_coeff
import Theorems.hex_bf.hex_20.Thm_Formalism_L2_SG_Pf_AllRowsPCount_res_mul
import Theorems.hex_02.hex_89.Thm_Formalism_L2_SG_Pf_AllRowsRedKer_redKerP_holds
import Theorems.hex_e0.hex_8b.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_ES_conj
import Theorems.hex_c5.hex_f3.Thm_Formalism_L2_SG_Pf_AllRowsTr_pA_mul
import Theorems.hex_b0.hex_01.Thm_Formalism_L2_SG_Pf_KppFwdPf_kppFwd_holds
import Theorems.hex_c8.hex_c2.Thm_Formalism_L2_SG_Pf_RedBasicsPf_coords
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem
import Theorems.hex_fd.hex_0a.Thm_Formalism_L2_SG_Pf_RedBasicsPf_val_sub
import Theorems.hex_37.hex_22.Thm_Formalism_L2_SG_Pf_RedConj0Pf_zcoef_A
import Theorems.hex_53.hex_47.Thm_Formalism_L2_SG_Pf_RhoSurjW_reduction_map_surjective
import Theorems.hex_a7.hex_7c.Thm_Formalism_L2_SG_Pf_RowDictPf_redMat_iff
import Theorems.hex_9d.hex_23.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mul
import Theorems.hex_c1.hex_69.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mv
import Theorems.hex_6f.hex_ed.Thm_P2M_Formalism_L2_SG_Pf_AllRowsEtAlg_hat_eT__bb4e427a6461
import Theorems.hex_d0.hex_53.Thm_P2M_Formalism_L2_SG_Pf_AllRowsPCount_mul_coeff_compl__ba738ba9c868
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open MeasureTheory NumberField Polynomial Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict
open scoped InnerProductSpace
namespace Formalism.L2.SG.AllRowsOf
section EtIntPf
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.RowDictPf
variable {D : D7} (X : HidaSetting D)
end EtIntPf
end Formalism.L2.SG.AllRowsOf
end
end
section
noncomputable section
open MeasureTheory NumberField Polynomial Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict
open scoped InnerProductSpace
namespace Formalism.L2.SG.AllRowsOf
section EtIntPf
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.RowDictPf
variable {D : D7} (X : HidaSetting D)
end EtIntPf
end Formalism.L2.SG.AllRowsOf
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.AllRowsClosed
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf
variable {D : D7} (X : HidaSetting D)
end Formalism.L2.SG.Pf.AllRowsClosed
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.AllRowsClosed
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf
variable {D : D7} (X : HidaSetting D)
end Formalism.L2.SG.Pf.AllRowsClosed
end
end
section
noncomputable section
open MonoidAlgebra
namespace Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
section Dlev
open Classical
open NumberField Matrix
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.RowDictPf
  Formalism.L2.SG.Pf.RedBasicsPf PIW.AdelClassFin
variable {D : D7} (X : HidaSetting D)
end Dlev
end Formalism.L2.SG.Pf.AllRowsPCount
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AllRowsRho
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst) (w : HeightOneSpectrum (𝓞 I.E))
end Formalism.L2.SG.Pf.AllRowsRho
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AllRowsRho
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst) (w : HeightOneSpectrum (𝓞 I.E))
variable {I} {m : ℕ}
end Formalism.L2.SG.Pf.AllRowsRho
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AllRowsRho
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst) (w : HeightOneSpectrum (𝓞 I.E))
end Formalism.L2.SG.Pf.AllRowsRho
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AllRowsRho
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst) (w : HeightOneSpectrum (𝓞 I.E))
end Formalism.L2.SG.Pf.AllRowsRho
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AllRowsRho
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst) (w : HeightOneSpectrum (𝓞 I.E))
variable {I} {m : ℕ}
end Formalism.L2.SG.Pf.AllRowsRho
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AllRowsRho
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst) (w : HeightOneSpectrum (𝓞 I.E))
variable {I} {m : ℕ}
end Formalism.L2.SG.Pf.AllRowsRho
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AllRowsRho
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst) (w : HeightOneSpectrum (𝓞 I.E))
theorem redMat0_of {p m : ℕ} {b : Fin m → Fin I.n → I.E} (hb : IsRedBasis0 I w b) {x : I.Gf}
    {M : Matrix (Fin m) (Fin m) (ZMod p)} (h : RedMatB I w p b x M) : RedMat0 I w p x M := ⟨b, hb, h⟩
end Formalism.L2.SG.Pf.AllRowsRho
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AllRowsRho
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst) (w : HeightOneSpectrum (𝓞 I.E))
variable {I} {m : ℕ}
theorem rhoB_spec (R : RedB I m) (x : Formalism.L2.SG.AllRowsOf.KSub I) :
    RedMatB I R.w R.p R.b x ((rhoB R x : GL (Fin m) (ZMod R.p)) : Matrix (Fin m) (Fin m) (ZMod R.p)) :=
  matB_spec R x.2
end Formalism.L2.SG.Pf.AllRowsRho
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AllRowsRhoX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin
  Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.AllRowsRho
  Formalism.L2.SG.AllRowsOf Formalism.MainNotions.ArithmeticCylinders
variable {D : D7} (X : HidaSetting D)
end Formalism.L2.SG.Pf.AllRowsRhoX
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AllRowsRhoX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin
  Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.AllRowsRho
  Formalism.L2.SG.AllRowsOf Formalism.MainNotions.ArithmeticCylinders
variable {D : D7} (X : HidaSetting D)
end Formalism.L2.SG.Pf.AllRowsRhoX
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AllRowsRhoX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin
  Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.AllRowsRho
  Formalism.L2.SG.AllRowsOf Formalism.MainNotions.ArithmeticCylinders
variable {D : D7} (X : HidaSetting D)
end Formalism.L2.SG.Pf.AllRowsRhoX
end
end
section
noncomputable section
open MonoidAlgebra
namespace Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
section Dlev
open Classical
open NumberField Matrix
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.RowDictPf
  Formalism.L2.SG.Pf.RedBasicsPf PIW.AdelClassFin
variable {D : D7} (X : HidaSetting D)
end Dlev
end Formalism.L2.SG.Pf.AllRowsPCount
end
end
section
noncomputable section
open MonoidAlgebra
namespace Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
section Gen
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)] (p : ι → Prop) [DecidablePred p]
end Gen
end Formalism.L2.SG.Pf.AllRowsPCount
end
end
section
noncomputable section
open MonoidAlgebra
namespace Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
section Dlev
open Classical
open NumberField Matrix
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.RowDictPf
  Formalism.L2.SG.Pf.RedBasicsPf PIW.AdelClassFin
variable {D : D7} (X : HidaSetting D)
end Dlev
end Formalism.L2.SG.Pf.AllRowsPCount
end
end
section
noncomputable section
open MonoidAlgebra
namespace Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
section Gen
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)] (p : ι → Prop) [DecidablePred p]
end Gen
end Formalism.L2.SG.Pf.AllRowsPCount
end
end
section
noncomputable section
open MonoidAlgebra
namespace Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
section Gen
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)] (p : ι → Prop) [DecidablePred p]
end Gen
end Formalism.L2.SG.Pf.AllRowsPCount
end
end
section
noncomputable section
open MonoidAlgebra
namespace Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
section Main
open Classical
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsES
  Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsEtAlg
variable {D : D7} (X : HidaSetting D)
theorem isCountIdem_cyl (k : Fin 2) (S : Set (Tup D k)) :
    X.B.I.IsCountIdem X.B.μf (D.host.g (1 - k)) (eT X (cyl D k S)) := by
  have hS := Formalism.L2.SG.Pf.AllRowsAdd.hS_X X
  obtain ⟨P, ψ, -, hK⟩ := Formalism.L2.SG.Pf.AllRowsClosed.kppShape_holds X
  have hmem := fun x => (hK x).1
  have hchi := fun x => (hK x).2
  let pj : (Σ k' : Fin 2, D.nd.PlG k') → Prop := fun kv => ¬ kv.1 = k
  let pk : (Σ k' : Fin 2, D.nd.PlG k') → Prop := fun kv => kv.1 = k
  have hsplit : Ehat hS = Ep P ψ pj * Ep P ψ pk := by
    rw [Ehat_eq hS P ψ hmem hchi]
    unfold Ep
    rw [pA_mul]
    congr 1
    funext kv
    by_cases hk : kv.1 = k
    · simp only [pj, pk, hk, not_true_eq_false, if_false, if_true, one_mul]; rfl
    · simp only [pj, pk, hk, not_false_eq_true, if_true, if_false, mul_one]; rfl
  have hz2 : res (Sub pk) (ES (cyl D k S)) * res (Sub pk) (ES (cyl D k S)) = res (Sub pk) (ES (cyl D k S)) := by
    apply MonoidAlgebra.ext; ext a
    rw [← res_mul _ _ (ES_supp k S) a, ES_idem, res_coeff]
  have hzc : ∀ y, res (Sub pk) (ES (cyl D k S)) * y = y * res (Sub pk) (ES (cyl D k S)) :=
    central_of_class _ fun g h => by
      rw [res_coeff, res_coeff]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact ES_conj _ _ _
  refine ⟨1, 1, D.host.g k, redD X k, res (Sub pj) (Ep P ψ pj), res (Sub pk) (ES (cyl D k S)),
    res (Sub pk) (Ep P ψ pk), D.host.g_prime k, ?_, charIdem_Ep P ψ pj, ?_, charIdem_Ep P ψ pk, hz2, hzc, ?_⟩
  · fin_cases k
    · exact D.host.g_ne
    · exact D.host.g_ne.symm
  · intro x hx hf
    have hred : (redD X k).red x = (⟨proj pj (rhoX X ⟨x, hx⟩), proj_mem _ _⟩, ⟨proj pk (rhoX X ⟨x, hx⟩), proj_mem _ _⟩) := by
      show (if hx : x ∈ X.B.I.Kset then _ else 1) = _
      exact dif_pos hx
    have hf' : (res (Sub pj) (Ep P ψ pj)).coeff (⟨proj pj (rhoX X ⟨x, hx⟩), proj_mem _ _⟩ : Sub pj) ≠ 0 := by
      rw [hred] at hf; exact hf
    rw [res_Ep_coeff] at hf'
    split_ifs at hf' with hU
    · set γ := proj pj (rhoX X ⟨x, hx⟩) with hγ
      have hJ : ∀ kv, JPred D.R.k (D.R.m / 2 - 1) (cjM P γ kv) := by
        intro kv
        by_cases hk : kv.1 = k
        · have h1 : γ kv = 1 := proj_mem pj _ kv (by simp [pj, hk])
          show PJ D.R.k (D.R.m / 2 - 1) (cj P γ kv)
          have h2 : cj P γ kv = 1 := by unfold cj; rw [h1]; simp
          rw [h2]; exact jPred_one _ _
        · exact hU kv hk
      have hy : ((sec hS γ : KSub X.B.I) : X.B.I.Gf) ∈ X.K2 := (hmem (sec hS γ)).2 (by rw [rho_sec]; exact hJ)
      have hdiv : D.host.g (1 - k) ∣ X.B.g := by
        rw [X.g_eq]; fin_cases k
        · exact dvd_mul_left _ _
        · exact dvd_mul_right _ _
      have hyU := levelSubgroup_unipotent_mod X hdiv hy
      have hz := (part_iff_j X k (sec hS γ) ⟨x, hx⟩).1 (by rw [rho_sec, hγ, proj_of_mem _ (proj_mem _ _)])
      have := unipMod_mul_Kg X hy.1 hyU hz
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] using this
    · exact absurd rfl hf'
  · intro x
    by_cases hx : x ∈ X.B.I.Kset
    · rw [if_pos hx]
      have hred : (redD X k).red x = (⟨proj pj (rhoX X ⟨x, hx⟩), proj_mem _ _⟩, ⟨proj pk (rhoX X ⟨x, hx⟩), proj_mem _ _⟩) := by
        show (if hx : x ∈ X.B.I.Kset then _ else 1) = _
        exact dif_pos hx
      rw [hred]
      have h1 := val_hat hS (biInv_eT X (cyl D k S)) ⟨x, hx⟩
      have hV : V X = (X.B.μf (X.B.I.Kg (D.host.g (1 - k) ^ 1) ∩ X.B.I.Kg (D.host.g k ^ 1))).toReal := by
        unfold V; rw [Kg_eq X k]
      rw [show eT X (cyl D k S) x = eT X (cyl D k S) ((⟨x, hx⟩ : KSub X.B.I) : X.B.I.Gf) from rfl, h1, hat_eT' hS,
        hsplit, mul_assoc, ← hV]
      rw [mul_coeff_compl' (p := pj) (q := pk) (fun kv => by simp [pj, pk]) _ _ (Ep_supp P ψ pj)
        (mul_supp _ _ (Ep_supp P ψ pk) (ES_supp k S))]
      have a1 : ∀ h : Sub pj, (res (Sub pj) (Ep P ψ pj)).coeff h = (Ep P ψ pj).coeff (h : G0g D.nd) :=
        fun h => res_coeff _ _ _
      have a2 : ∀ h : Sub pk, (res (Sub pk) (ES (cyl D k S)) * res (Sub pk) (Ep P ψ pk)).coeff h =
          (Ep P ψ pk * ES (cyl D k S)).coeff (h : G0g D.nd) := fun h => by
        rw [hzc (res (Sub pk) (Ep P ψ pk)), ← res_mul (Ep P ψ pk) (ES (cyl D k S)) (Ep_supp P ψ pk)]
      show _ = (res (Sub pj) (Ep P ψ pj)).coeff (⟨proj pj (rhoX X ⟨x, hx⟩), proj_mem _ _⟩ : Sub pj) *
        (res (Sub pk) (ES (cyl D k S)) * res (Sub pk) (Ep P ψ pk)).coeff
          (⟨proj pk (rhoX X ⟨x, hx⟩), proj_mem _ _⟩ : Sub pk) / (V X : ℂ)
      simp only [a1, a2]
    · rw [if_neg hx]; exact eT_of_not_mem X _ hx
end Main
end Formalism.L2.SG.Pf.AllRowsPCount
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
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
theorem solution (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ) (hψ₀ : ∀ k, ψ₀ k ≠ 1)
    (hL : Formalism.L2.SG.AllRowsOf.RowsLab X) :
    Formalism.MainNotions.N.CylinderCountFamily.PCountTie D (Formalism.L2.SG.Pf.AllRowsClosed.allRowsOfL X ψ₀ hψ₀ hL).toAt := by
  exact fun k S => Or.inr (Formalism.L2.SG.Pf.AllRowsPCount.isCountIdem_cyl X k S)

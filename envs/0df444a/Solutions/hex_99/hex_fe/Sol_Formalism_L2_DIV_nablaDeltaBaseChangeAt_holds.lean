-- Prove2me | solution 1 for Formalism.L2.DIV.nablaDeltaBaseChangeAt_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:03:31.605204+00:00
-- url     : https://prove2.me/submissions/ba2806b2-dc7e-4a9d-ba15-e4e34fe46eeb

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_73.hex_81.Thm_Formalism_L2_DIV_baseChangeDualFrame_holds
import Theorems.hex_fa.hex_30.Thm_Formalism_L2_DIV_dualFrameLattice_holds
import Theorems.hex_8a.hex_e7.Thm_Formalism_L2_DIV_latticeBasisExists_holds
import Theorems.hex_41.hex_ab.Thm_Formalism_L2_DIV_lc_iInf_locP
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP
import Theorems.hex_d8.hex_98.Thm_Formalism_L2_DIV_localization_mono
import Theorems.hex_99.hex_5a.Thm_Formalism_L2_DIV_nabDelBaseChangeAt_of
import Theorems.hex_ea.hex_b8.Thm_Formalism_L2_DIV_nablaDeltaBaseChange_holds
import Theorems.hex_02.hex_af.Thm_Formalism_L2_DIV_nb_comm_nab
import Theorems.hex_dd.hex_e4.Thm_Formalism_L2_DIV_nb_entries
import Theorems.hex_31.hex_95.Thm_Formalism_L2_DIV_nb_mem_at
import Theorems.hex_8e.hex_99.Thm_Formalism_L2_DIV_nb_mem_locP
import Theorems.hex_30.hex_5a.Thm_Formalism_L2_DIV_nb_mul_smul
import Theorems.hex_b7.hex_9d.Thm_Formalism_L2_DIV_nb_nabStd_le_VV
import Theorems.hex_3a.hex_dc.Thm_Formalism_L2_DIV_nb_osmul
import Theorems.hex_83.hex_62.Thm_Formalism_L2_DIV_nb_sandwich_fam
import Theorems.hex_a2.hex_f5.Thm_Formalism_L2_DIV_nb_scale
import Theorems.hex_b7.hex_b8.Thm_Formalism_L2_DIV_nb_smul_comm
import Theorems.hex_38.hex_cf.Thm_Formalism_L2_DIV_nb_smul_mem
import Theorems.hex_63.hex_d0.Thm_Formalism_L2_DIV_nb_transLat_eq
import Theorems.hex_77.hex_4b.Thm_Formalism_L2_DIV_polyAction_mul
import Theorems.hex_b6.hex_fa.Thm_Formalism_L2_DIV_tauLatticeLattice_holds
import Theorems.hex_b9.hex_d6.Thm_P2M_Formalism_L2_DIV_polyAction_one__f4d3cf3e4198
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section Lattice
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
theorem actP_smul₂ (lam : ι → DomWeight n) (g : ι → GL (Fin n) K) (r : 𝓞 K) (F : Pol K ι n) :
    actP lam g (r • F) = r • actP lam g F := LinearMap.map_smul_of_tower _ r F
end Lattice
end Formalism.L2.DIV
end
end
section
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section Lattice
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
theorem nb_at_comm {lam : ι → DomWeight n} {T : Submodule (𝓞 K) (Pol K ι n)} (hc : NbComm lam T)
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    ∃ e : 𝓞 K, e ≠ 0 ∧
      (∀ w, ∀ x ∈ nbAt lam T M w, e • x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nabStd K lam)) ∧
      (∀ w, ∀ x ∈ nabStd K lam, e • x ∈ nbAt lam T M w) := by
  obtain ⟨c, hc0, hc1, hc2⟩ := hc
  obtain ⟨d, hd0, hd⟩ := nb_sandwich_fam M hM
  refine ⟨c * d ^ nbN lam, mul_ne_zero hc0 (pow_ne_zero _ hd0), fun w x hx => ?_, fun w x hx => ?_⟩
  · choose B hB using fun τ => latticeBasisExists_holds K n (M τ) (hM τ) w
    have h1 := localization_mono w.asIdeal hc2 ((nb_mem_at lam T M w x).1 hx B hB)
    have h2 := nb_scale w lam d B (fun τ => (nb_entries w (M τ) (B τ) (hB τ) d (hd τ).1 (hd τ).2).1)
      (fun τ => (nb_entries w (M τ) (B τ) (hB τ) d (hd τ).1 (hd τ).2).2) _ h1
    rw [← polyAction_mul, mul_inv_cancel, polyAction_one₂] at h2
    rw [nb_mul_smul]
    exact nb_smul_mem _ c h2
  · rw [nb_mem_at]
    intro B hB
    have h2 := nb_scale w lam d B⁻¹ (fun τ => (nb_entries w (M τ) (B τ) (hB τ) d (hd τ).1 (hd τ).2).2)
      (fun τ a b => by
        have := (nb_entries w (M τ) (B τ) (hB τ) d (hd τ).1 (hd τ).2).1 a b
        simpa using this) x (lc_le_locP w _ hx)
    rw [nb_mul_smul, actP_smul₂, actP_smul₂]
    obtain ⟨s, hs, h3⟩ := (nb_mem_locP w _ _).1 h2
    refine (nb_mem_locP w _ _).2 ⟨s, hs, ?_⟩
    rw [nb_smul_comm]
    exact hc1 _ h3
end Lattice
end Formalism.L2.DIV
end
end
section
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section Lattice
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
theorem nb_global {lam : ι → DomWeight n} {T : Submodule (𝓞 K) (Pol K ι n)} (hc : NbComm lam T)
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    ∃ e : 𝓞 K, e ≠ 0 ∧ (∀ x ∈ transLat lam T M, e • x ∈ nabStd K lam) ∧
      (∀ x ∈ nabStd K lam, e • x ∈ transLat lam T M) := by
  obtain ⟨e, he, h1, h2⟩ := nb_at_comm hc M hM
  refine ⟨e, he, fun x hx => ?_, fun x hx => ?_⟩
  · rw [nb_transLat_eq, Submodule.mem_iInf] at hx
    have : e • x ∈ ⨅ w : HeightOneSpectrum (𝓞 K), Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nabStd K lam) := by
      rw [Submodule.mem_iInf]
      exact fun w => h1 w x (hx w)
    rwa [lc_iInf_locP] at this
  · rw [nb_transLat_eq, Submodule.mem_iInf]
    exact fun w => h2 w x hx
end Lattice
end Formalism.L2.DIV
end
end
section
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section Lattice
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
theorem nb_le_VV {lam : ι → DomWeight n} {T : Submodule (𝓞 K) (Pol K ι n)} (hc : NbComm lam T)
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) (F : Pol K ι n)
    (hF : F ∈ transLat lam T M) : F ∈ VV K lam := by
  obtain ⟨e, he, h1, -⟩ := nb_global hc M hM
  have h := nb_nabStd_le_VV lam _ (h1 F hF)
  rw [nb_osmul] at h
  have he' : algebraMap (𝓞 K) K e ≠ 0 := by
    rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  have := (VV K lam).smul_mem (algebraMap (𝓞 K) K e)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ he', one_smul] at this
end Lattice
end Formalism.L2.DIV
end
end
section
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section Lattice
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
theorem nablaLeVV_holds : NabLeVV := by
  intro K _ _ ι _ n lam M hM F hF
  exact nb_le_VV (nb_comm_nab lam) M hM F hF
end Lattice
end Formalism.L2.DIV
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
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
theorem solution : NabDelBaseChangeAt := by
  exact nabDelBaseChangeAt_of nablaDeltaBaseChange_holds nablaLeVV_holds tauLatticeLattice_holds dualFrameLattice_holds
    baseChangeDualFrame_holds

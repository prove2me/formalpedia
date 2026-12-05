-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.memInd2_mulChi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:31.879639+00:00
-- url     : https://prove2.me/submissions/4bd564f6-7d61-40b1-b519-e5f714c2c773

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Theorems.hex_7c.hex_2b.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_chiDet_lev_absC
import Theorems.hex_26.hex_2a.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_chiDet_unip_absC
import Theorems.hex_af.hex_4c.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_sum_mem_tens2
import Theorems.hex_31.hex_44.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_tensor_pair_finite_sum
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
private theorem portHelperaf1f1a5e8623 (χ : HChar E) (φ : Sm E a) (g : GA E a) :
    (mulChi a χ φ).1 g = φ.1 g * (chiDet a χ g : ℂˣ) := rfl
end GlobalTheory.CuspRep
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
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.ParabolicProjection
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem solution {r s : ℕ} {A A' : Submodule ℂ (Sm E r)} {B B' : Submodule ℂ (Sm E s)} (z : ℂ)
    (hA : ∀ ψ ∈ A, mulChi r (Model.absC E z) ψ ∈ A') (hB : ∀ ψ ∈ B, mulChi s (Model.absC E z) ψ ∈ B')
    {φ : Sm E (r + s)} (h : MemInd2 A B φ) : MemInd2 A' B' (mulChi (r + s) (Model.absC E z) φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x g => ?_, fun k g => ?_⟩
  · rw [GlobalTheory.CuspRep.portHelperaf1f1a5e8623, GlobalTheory.CuspRep.portHelperaf1f1a5e8623, h1, map_mul, chiDet_unip_absC, one_mul]
  · obtain ⟨n, ψ₁, ψ₂, m₁, m₂, e⟩ := tensor_pair_finite_sum (h2 k g)
    have key := sum_mem_tens2 (V₁ := A') (V₂ := B')
      (ψ₁ := fun i => ((chiDet (r + s) (Model.absC E z)
        (infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) g) : ℂˣ) : ℂ) • mulChi r (Model.absC E z) (ψ₁ i))
      (ψ₂ := fun i => mulChi s (Model.absC E z) (ψ₂ i))
      (fun i => A'.smul_mem _ (hA _ (m₁ i))) (fun i => hB _ (m₂ i))
    convert key using 1
    funext m
    rw [GlobalTheory.CuspRep.portHelperaf1f1a5e8623, e m, map_mul, chiDet_lev_absC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, GlobalTheory.CuspRep.portHelperaf1f1a5e8623, Units.val_mul]
    ring

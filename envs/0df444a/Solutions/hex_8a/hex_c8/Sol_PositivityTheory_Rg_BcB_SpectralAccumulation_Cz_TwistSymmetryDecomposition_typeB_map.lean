-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistSymmetryDecomposition.typeB_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:38:19.683168+00:00
-- url     : https://prove2.me/submissions/ba7e516b-6ed4-46ad-bbbc-3dc2322e0111

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_82.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PChordA
import Definitions.hex_bb.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTw
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Definitions.hex_4d.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SeparationOfSixInputs
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_cc.hex_a0.Thm_GlobalTheory_CompactDS_HasModel_add
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz
open PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistSymmetryDecomposition
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistSymmetryDecomposition
theorem _root_.solution {N : ℕ} {K : Subgroup (GL (Fin N) (Af E))} {W : Submodule ℂ (Kinf E N → ℂ)}
    {U : Submodule ℂ (Sm E N)} {T : Sm E N →ₗ[ℂ] Sm E N} (haut : ∀ φ ∈ U, IsAutForm φ)
    (hTe : ∀ o, ∀ ψ ∈ U, T (act o ψ) = act o (T ψ)) {φ : Sm E N} (hφ : φ ∈ U) (hT : TypeB K W φ) :
    TypeB K W (T φ) := by
  obtain ⟨hK, hW⟩ := hT
  constructor
  · intro u hu g
    have e1 : act (Op.fin u) φ = φ := Subtype.ext (funext fun x => hK u hu x)
    calc (T φ).1 (g * finGL E N u) = (act (Op.fin u) (T φ)).1 g := rfl
      _ = (T φ).1 g := by rw [← hTe _ φ hφ, e1]
  · intro g
    set V : Submodule ℂ (Sm E N) := Submodule.span ℂ (Set.range fun k => cptRep E N k φ) with hV
    have : FiniteDimensional ℂ V := (haut φ hφ).kfin
    have hF : ∀ k, cptRep E N k φ ∈ V := fun k => Submodule.subset_span ⟨k, rfl⟩
    let Sd : Submodule ℂ (Module.Dual ℂ V) := Submodule.span ℂ (Set.range fun h : GA E N => evalAt h ∘ₗ V.subtype)
    have hco : Sd.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      rw [Submodule.mem_bot]
      apply Subtype.ext
      apply Subtype.ext
      funext h
      exact hv _ (Submodule.subset_span ⟨h, rfl⟩)
    have htop : Sd = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Sd), hco, Submodule.dualAnnihilator_bot]
    have key : ∀ f ∈ Sd, (fun k => f ⟨cptRep E N k φ, hF k⟩) ∈ W := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, rfl⟩ := hx
        exact hW h
      | zero => exact W.zero_mem
      | add x y _ _ hx hy => exact W.add_mem hx hy
      | smul a x _ hx => exact W.smul_mem a hx
    have hℓ := key (evalAt g ∘ₗ T ∘ₗ V.subtype) (htop ▸ Submodule.mem_top)
    convert hℓ using 1
    funext k
    change (T φ).1 (g * infGL E N (Unitary.toUnits k)) = (T (cptRep E N k φ)).1 g
    calc (T φ).1 (g * infGL E N (Unitary.toUnits k)) = (act (Op.cpt k) (T φ)).1 g := rfl
      _ = (T (cptRep E N k φ)).1 g := by rw [← hTe _ φ hφ]; rfl
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistSymmetryDecomposition

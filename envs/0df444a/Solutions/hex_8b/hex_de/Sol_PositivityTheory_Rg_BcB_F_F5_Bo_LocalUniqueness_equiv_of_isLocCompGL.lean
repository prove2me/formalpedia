-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F5.Bo.LocalUniqueness.equiv_of_isLocCompGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:33:11.602337+00:00
-- url     : https://prove2.me/submissions/c8c97fa1-2382-4133-8c47-a243f69809f3

import Definitions.hex_32.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinDiscNOf
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_be.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_LocUniq
import Theorems.hex_74.hex_05.Thm_PositivityTheory_Rg_BcB_F_F5_Bo_LocalUniqueness_isoPart_opD
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_45.Thm_GlobalTheory_CuspRep_LocUniq_equiv_of_isoPart
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.DiscLocEx
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.F5.Bo PositivityTheory.Rg.BcB.F.F5.Bo.LocalUniqueness
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Rg.BcB.F.F5.Bo.LocalUniqueness
theorem _root_.solution {V : Submodule ℂ (Sm E a)} (hV : IsDiscrete V) (w : HeightOneSpectrum (𝓞 E))
    (σ σ' : SmIrr (GL (Fin a) (w.adicCompletion E))) (h : IsLocCompGL V w σ) (h' : IsLocCompGL V w σ') :
    Nonempty (σ.ρ.Equiv σ'.ρ) := by
  obtain ⟨f, h0, hfV, hf⟩ := h
  obtain ⟨f', h0', hfV', hf'⟩ := h'
  let F : σ.V →ₗ[ℂ] V := f.codRestrict V hfV
  let F' : σ'.V →ₗ[ℂ] V := f'.codRestrict V hfV'
  have hF : ∀ g v, F (σ.ρ g v) = locRepD hV.stable w g (F v) := fun g v => Subtype.ext (hf g v)
  have hF' : ∀ g v, F' (σ'.ρ g v) = locRepD hV.stable w g (F' v) := fun g v => Subtype.ext (hf' g v)
  have := σ.irred
  have := σ'.irred
  refine GlobalTheory.CuspRep.LocUniq.equiv_of_isoPart σ.ρ σ'.ρ (locRepD hV.stable w) ?_
    ⟨F', fun g => LinearMap.ext (hF' g)⟩ fun e => h0' (LinearMap.ext fun v => ?_)
  · have hm := Submodule.map_injective_of_injective V.injective_subtype
    rcases hV.irred ((GlobalTheory.CuspRep.LocUniq.isoPart σ.ρ (locRepD hV.stable w)).map V.subtype)
      (Submodule.map_subtype_le _ _) (by
        rintro o _ ⟨x, hx, rfl⟩
        exact ⟨_, isoPart_opD hV.stable w σ.ρ o hx, rfl⟩) with h1 | h1
    · refine absurd (LinearMap.ext fun v => ?_) h0
      have h2 : GlobalTheory.CuspRep.LocUniq.isoPart σ.ρ (locRepD hV.stable w) = ⊥ := hm (h1.trans (Submodule.map_bot _).symm)
      have h3 : F v ∈ GlobalTheory.CuspRep.LocUniq.isoPart σ.ρ (locRepD hV.stable w) :=
        Submodule.mem_iSup_of_mem (⟨F, fun g => LinearMap.ext (hF g)⟩ : σ.ρ.IntertwiningMap (locRepD hV.stable w))
          ⟨v, rfl⟩
      rw [h2] at h3
      exact congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h3)
    · exact hm (h1.trans (Submodule.map_subtype_top _).symm)
  · have := congrArg (fun T : σ'.ρ.IntertwiningMap (locRepD hV.stable w) => (T.toLinearMap v : Sm E a)) e
    exact this
end PositivityTheory.Rg.BcB.F.F5.Bo.LocalUniqueness

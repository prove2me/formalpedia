-- Prove2me | solution 1 for GlobalTheory.LocalSaturation.locSat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:41:32.5753+00:00
-- url     : https://prove2.me/submissions/63b170c7-b208-4f33-860a-61f4fb13e35c

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Theorems.hex_37.hex_e2.Thm_GlobalTheory_LocalSaturation_mem_tensorSpan_of_map
import Theorems.hex_47.hex_1c.Thm_GlobalTheory_LocalSaturation_intCrys_saturated
import Theorems.hex_f8.hex_6b.Thm_GlobalTheory_LocalSaturation_cob_mem_tensorSpan
import Theorems.hex_19.hex_13.Thm_GlobalTheory_LocalSaturation_smul_mem_Z1
import Theorems.hex_17.hex_08.Thm_GlobalTheory_LocalSaturation_continuous_Tgl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9a.hex_d8.Thm_GlobalTheory_BlochKatoIntegralScalars_mem_of_mk_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.LocalSaturation
namespace GlobalTheory.LocalSaturation
theorem _root_.solution (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X)
    (i : X.Tw) (s : X.Sig i) (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ]
    [IsLocalHom (algebraMap (X.O0 i) Λ)] (κ : GE N →* Λˣ) (htriv : TrivAbove κ (X.l i)) : LocSat bkP i s κ := by
  intro v hv B' B _ _ _ _ _ _ _ _ hB f hf y hy
  have hκ : ∀ g ∈ DecV N v, κ g = 1 := htriv v hv _ (N.plOm.2 v)
  have hB' : Tors Λ B' := fun b => by
    obtain ⟨n, hn⟩ := hB (f b)
    exact ⟨n, fun x hx => hf (by rw [map_smul, hn x hx, map_zero])⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  unfold bkOn at hy ⊢
  rw [dif_pos hv] at hy ⊢
  have h1 : (fun g j => f (z.1 g j)) ∈ tensorSpan (algebraMap (X.O0 i) Λ)
      (intCrys (bkP.br i v hv) (D.loc (X.l i)) (Tgl i s)) B := by
    refine GlobalTheory.BlochKatoIntegralScalars.mem_of_mk_mem_span ((repOn (Tgl i s) κ B).comp (DecV N v).subtype) _
      (cob_mem_tensorSpan _ _ _ κ B (continuous_Tgl i s) hκ) _ ?_
      (cocycles1MapOfEquivariant _ _ (f.compLeft (Fin D.R.r)) continuous_of_discreteTopology
        (fun g m => repOn_map (Tgl i s) κ f g.1 m) z) hy
    rintro x ⟨w, c, y, b, hc, hcy, hw, rfl⟩
    refine ⟨w, Submodule.subset_span ⟨y, ?_, b, hw⟩, rfl⟩
    change GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles.IsCrysCocycle _ _ _ _
    unfold GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles.IsCrysCocycle
    convert hc using 1
    funext g j
    rw [← hcy, MulEquiv.apply_symm_apply]
  have h2 := mem_tensorSpan_of_map _ _ (intCrys_saturated _ _ _) f hf z.1 h1
  have h3 : ∀ L : Submodule Λ (H1 ((repOn (Tgl i s) κ B').comp (DecV N v).subtype)),
      tensorSpan (algebraMap (X.O0 i) Λ) (intCrys (bkP.br i v hv) (D.loc (X.l i)) (Tgl i s)) B' ≤
        (L.comap (Submodule.mkQ _)).map (Z1 ((repOn (Tgl i s) κ B').comp (DecV N v).subtype)).subtype →
      Submodule.Quotient.mk z ∈ L := by
    intro L hL
    obtain ⟨u, hu, h⟩ := hL h2
    obtain rfl : u = z := Subtype.ext h
    exact hu
  refine h3 _ (Submodule.span_le.2 ?_)
  rintro φ ⟨c, hc, b, hφ⟩
  refine ⟨⟨_, smul_mem_Z1 _ _ _ κ B' (X.twistBaseCoefficientRing_isAdic i) hB' hκ hc b⟩, Submodule.subset_span
    ⟨_, _, c, b, hc, fun g a => ?_, fun _ _ => rfl, rfl⟩, ?_⟩
  · rw [MulEquiv.symm_apply_apply]
  · funext g j
    exact (hφ g j).symm
end GlobalTheory.LocalSaturation

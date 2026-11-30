-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.LocSBPf.exists_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:51:43.745313+00:00
-- url     : https://prove2.me/submissions/9d030f36-273e-4c6e-a2d6-46a15a87d788

import Mathlib
import Definitions.hex_b7.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSKfOrb
import Definitions.hex_3d.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmA
import Definitions.hex_f7.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmC
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_c8.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoGram
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Definitions.hex_10.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensPos
import Definitions.hex_ae.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSLocSB
import Theorems.hex_65.hex_5d.Thm_Formalism_L2_SG_Pf_NcS_LocSBPf_gram_smul
import Theorems.hex_60.hex_3d.Thm_Formalism_L2_SG_Pf_NcS_LocSBPf_continuous_act
import Theorems.hex_69.hex_e7.Thm_Formalism_L2_SG_Pf_NcS_LocSBPf_kv_compact_open
import Theorems.hex_8f.hex_81.Thm_Formalism_L2_SG_Pf_NcS_LocSBPf_exists_cc_tup
import Theorems.hex_ce.hex_05.Thm_PI_VolStabSW_continuous_gramR
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_fc.hex_21.Thm_PI_VolStabS_LocPosW_gramR_ratTup
import Theorems.hex_cd.hex_3f.Thm_PI_VolStabS_RestrProdG_t2_tensor_product
import Theorems.hex_fb.hex_3f.Thm_PI_VolStabS_continuous_gramR
import Theorems.hex_bb.hex_2e.Thm_PI_VolStabS_locallyCompact_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.LocSBPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain
  MeasureTheory Topology Filter
open Formalism.L2.SG.Pf.NcS.FinVolSk Formalism.L2.SG.Pf.NcS.KfOrbPf
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [FiniteDimensional F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {a : ℕ} (X0 : Fin a → Fin n → E)
namespace Formalism.L2.SG.Pf.NcS.LocSBPf
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L)
    (hW : ∀ X : Fin a → Fin n → Fv F v ⊗[F] E, gramR (Fv F v) σ J X = (gramE σ J X0).map (inclR (Fv F v)) →
      ∃ g : HA (Fv F v) σ J, g • ratTup (F := F) (Fv F v) X0 = X) :
    ∃ C : Set (Fin a → Fin n → Fv F v ⊗[F] E), IsClopen C ∧ IsCompact C ∧
      C ∩ {X | gramR (Fv F v) σ J X = (gramE σ J X0).map (inclR (Fv F v))} =
        {X | ∃ k ∈ Formalism.L2.SG.TypedSets.Kv σ J (L : Set (Fin n → E)) v, X = k • ratTup (F := F) (Fv F v) X0} := by
  classical
  have : LocallyCompactSpace (Fv F v) := PI.VolStabS.locallyCompact_Fv F v
  have : T2Space (Fv F v ⊗[F] E) := PI.VolStabS.RestrProdG.t2_tensor_product (Fv F v)
  set Tv : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E) := (gramE σ J X0).map (inclR (F := F) (Fv F v)) with hTv
  set Yv := ratTup (F := F) (Fv F v) X0 with hYv
  set LT : Set (Fin a → Fin n → Fv F v ⊗[F] E) := {X | gramR (Fv F v) σ J X = Tv} with hLT
  set KY : Set (Fin a → Fin n → Fv F v ⊗[F] E) :=
    {X | ∃ k ∈ Formalism.L2.SG.TypedSets.Kv σ J (L : Set (Fin n → E)) v, X = k • Yv} with hKY
  have hYLT : Yv ∈ LT := PI.VolStabS.LocPosW.gramR_ratTup (Fv F v) σ J X0
  have hLTcl : IsClosed LT := by
    have : T2Space (Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) :=
      inferInstanceAs (T2Space (Fin a → Fin a → Fv F v ⊗[F] E))
    exact isClosed_eq (PI.VolStabS.continuous_gramR (Fv F v) σ J) continuous_const
  have hsmulLT : ∀ (g : HA (Fv F v) σ J) (X : Fin a → Fin n → Fv F v ⊗[F] E), X ∈ LT → g • X ∈ LT := by
    intro g X hX
    show gramR (Fv F v) σ J (g • X) = Tv
    rw [gram_smul]
    exact hX
  let S : SubMulAction (HA (Fv F v) σ J) (Fin a → Fin n → Fv F v ⊗[F] E) :=
    { carrier := LT, smul_mem' := fun g X hX => hsmulLT g X hX }
  have : ContinuousSMul (HA (Fv F v) σ J) S :=
    ⟨continuous_induced_rng.2 ((continuous_act σ J (Fv F v)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  have : MulAction.IsPretransitive (HA (Fv F v) σ J) S := ⟨fun x y => by
    obtain ⟨g, hg⟩ := hW x.1 x.2
    obtain ⟨h, hh⟩ := hW y.1 y.2
    refine ⟨h * g⁻¹, Subtype.ext ?_⟩
    show (h * g⁻¹) • x.1 = y.1
    rw [← hg, smul_smul, inv_mul_cancel_right, hh]⟩
  have : LocallyCompactSpace S := hLTcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (HA (Fv F v) σ J) :=
    PI.VolStabS.TopoAF.secondCountable_HA_of (Fv F v) σ J
  have : SigmaCompactSpace (HA (Fv F v) σ J) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hop := isOpenMap_smul_of_sigmaCompact (G := HA (Fv F v) σ J) (X := S) ⟨Yv, hYLT⟩
  obtain ⟨hKc, hKo⟩ := kv_compact_open σ J L hL v
  obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.1 (hop _ hKo)
  have hKYO : KY ⊆ O := by
    rintro _ ⟨k, hk, rfl⟩
    have : (⟨k • Yv, hsmulLT k Yv hYLT⟩ : S) ∈ Subtype.val ⁻¹' O := by
      rw [hOeq]; exact ⟨k, hk, rfl⟩
    exact this
  have hOLT : O ∩ LT ⊆ KY := by
    rintro X ⟨hXO, hXT⟩
    have : (⟨X, hXT⟩ : S) ∈ Subtype.val ⁻¹' O := hXO
    rw [hOeq] at this
    obtain ⟨k, hk, hkX⟩ := this
    exact ⟨k, hk, (congrArg Subtype.val hkX).symm⟩
  have hKYLT : KY ⊆ LT := by
    rintro _ ⟨k, hk, rfl⟩
    exact hsmulLT k Yv hYLT
  have hKYc : IsCompact KY := by
    have e : KY = (fun k : HA (Fv F v) σ J => k • Yv) ''
        (Formalism.L2.SG.TypedSets.Kv σ J (L : Set (Fin n → E)) v) := by
      ext X
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
    rw [e]
    exact hKc.image ((continuous_act σ J (Fv F v)).comp (continuous_id.prodMk continuous_const))
  choose W hWo hWc hyW hWO using fun y : KY => exists_cc_tup v hOo (hKYO y.2)
  obtain ⟨t, ht⟩ := hKYc.elim_finite_subcover (fun y : KY => W y) (fun y => (hWo y).isOpen)
    (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyW _⟩)
  refine ⟨⋃ y ∈ t, W y, isClopen_biUnion_finset fun y _ => hWo y, t.isCompact_biUnion fun y _ => hWc y, ?_⟩
  ext X
  constructor
  · rintro ⟨hXC, hXT⟩
    obtain ⟨y, -, hy⟩ := Set.mem_iUnion₂.1 hXC
    exact hOLT ⟨hWO y hy, hXT⟩
  · intro hX
    exact ⟨ht hX, hKYLT hX⟩
end Formalism.L2.SG.Pf.NcS.LocSBPf

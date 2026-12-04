-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.chart_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:13:29.801608+00:00
-- url     : https://prove2.me/submissions/d7005954-c3f5-40de-b966-e8aa131f521a

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
import Theorems.hex_2e.hex_cc.Thm_GlobalTheory_CompanionTheory_ChartBijOf_chart_loc
import Theorems.hex_1b.hex_dd.Thm_GlobalTheory_CompanionTheory_ChartBijOf_chart_pres
import Theorems.hex_2e.hex_d1.Thm_GlobalTheory_CompanionTheory_ChartBijOf_chart_alt_alt
import Theorems.hex_64.hex_41.Thm_GlobalTheory_CompanionTheory_ChartBijOf_away_of_equiv
import Theorems.hex_f4.hex_af.Thm_GlobalTheory_CompanionTheory_ChartBijOf_glue_rings
import Theorems.hex_1a.hex_9b.Thm_GlobalTheory_CompanionTheory_ChartBijOf_pres_transport
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_71.hex_3f.Thm_GlobalTheory_CompanionTheory_ChartBijOf_inf_le_C
import Theorems.hex_2e.hex_2b.Thm_GlobalTheory_Retract_etale
import Theorems.hex_59.hex_08.Thm_GlobalTheory_Serre_IsTensor_etale
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution (K : Type) [Field K] (W Z Y : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K)) (i : W ⟶ Z)
    (π : Y ⟶ Z) (d : ℕ) (V : Z.Opens) (c : BChart q i π d V) :
    ∃ (C : ChartRings K (Sec q V) c.n d) (b : ∀ S : Finset (Fin d), S.Nonempty → (C.R S ≃ₐ[K] Sec (π ≫ q) (S.inf c.C))),
      (∀ (S T : Finset (Fin d)) (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) (y : C.R S),
        b T hT (C.res h y) = rs (Finset.inf_mono h) (b S hS y)) ∧
      (∀ (T : Finset (Fin d)) (hT : T.Nonempty) (g : Sec q V),
        b T hT (C.res (Finset.empty_subset T) (C.base.symm g)) = (π.appLE V (T.inf c.C) (inf_le_pre c hT)).hom g) ∧
      (∀ j, C.t j = c.t j) := by
  obtain ⟨R, res, base, b, res_id, res_comp, hb1, hb2⟩ := glue_rings (K := K) (Sec q V) (fun S : Finset (Fin d) => Sec (π ≫ q) (S.inf c.C))
    (fun h => secRes (π ≫ q) (Finset.inf_mono h))
    (fun S h y => by
      change (Y.presheaf.map (homOfLE _).op).hom y = y
      simp)
    (fun h h' y => by
      change (Y.presheaf.map (homOfLE _).op).hom ((Y.presheaf.map (homOfLE _).op).hom y) = (Y.presheaf.map (homOfLE _).op).hom y
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl)
    (fun S hS => secPull q π (inf_le_pre c hS))
    (fun h hS hT x => by
      change (Y.presheaf.map (homOfLE _).op).hom ((π.appLE V _ _).hom x) = (π.appLE V _ _).hom x
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map])
  refine ⟨{ x := c.x, t := c.t, etale := c.etale, R := fun S => R S, cr := fun S => inferInstance, alg := fun S => inferInstance,
            res := res, res_id := res_id, res_comp := res_comp, base := base,
            u := fun S k hk j => (b S ⟨k, hk⟩).symm (rs (inf_le_C c hk) (c.u k j)),
            t_eq := ?_, u_res := ?_, chart_surj := ?_, chart_ker := ?_, loc := ?_ }, b, hb1, hb2, fun j => rfl⟩
  · intro S k hk j
    apply (b S ⟨k, hk⟩).injective
    rw [map_mul, hb2, hb2, AlgEquiv.apply_symm_apply]
    exact chart_alt_alt c S k hk j
  · intro S T h k hk j
    apply (b T ⟨k, h hk⟩).injective
    rw [hb1 S T h ⟨k, hk⟩ ⟨k, h hk⟩, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    change (Y.presheaf.map (homOfLE _).op).hom ((Y.presheaf.map (homOfLE _).op).hom _) = (Y.presheaf.map (homOfLE _).op).hom _
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  · intro k
    letI : Algebra (Sec q V) (R {k}) := ((res (Finset.empty_subset {k})).toRingHom.comp base.symm.toRingHom).toAlgebra
    intro y
    have hk : ({k} : Finset (Fin d)).Nonempty := Finset.singleton_nonempty k
    obtain ⟨p, hp⟩ := (chart_pres c k).1 (b {k} hk y)
    refine ⟨p, (b {k} hk).injective ?_⟩
    refine Eq.trans ?_ hp
    exact pres_transport (A := Sec q V) (R := R {k}) (B := Sec (π ≫ q) (({k} : Finset (Fin d)).inf c.C))
      (secPull q π (inf_le_pre c hk)).toRingHom (b {k} hk).toRingEquiv (fun a => hb2 {k} hk a) _ _
      (fun j => AlgEquiv.apply_symm_apply _ _) p
  · intro k
    letI : Algebra (Sec q V) (R {k}) := ((res (Finset.empty_subset {k})).toRingHom.comp base.symm.toRingHom).toAlgebra
    have hk : ({k} : Finset (Fin d)).Nonempty := Finset.singleton_nonempty k
    refine Eq.trans ?_ (chart_pres c k).2
    ext p
    rw [RingHom.mem_ker, RingHom.mem_ker]
    have hp := pres_transport (A := Sec q V) (R := R {k}) (B := Sec (π ≫ q) (({k} : Finset (Fin d)).inf c.C))
      (secPull q π (inf_le_pre c hk)).toRingHom (b {k} hk).toRingEquiv (fun a => hb2 {k} hk a)
      (fun j => (b {k} hk).symm (rs (inf_le_C c (Finset.mem_singleton_self k)) (c.u k j)))
      (fun j => rs (inf_le_C c (Finset.mem_singleton_self k)) (c.u k j)) (fun j => AlgEquiv.apply_symm_apply _ _) p
    refine Iff.trans ?_ (Eq.congr_left hp)
    exact (map_eq_zero_iff _ (b {k} hk).injective).symm
  · intro S k hk
    letI : Algebra (R {k}) (R S) := (res (Finset.singleton_subset_iff.2 hk)).toRingHom.toAlgebra
    have hk1 : ({k} : Finset (Fin d)).Nonempty := Finset.singleton_nonempty k
    have hS : S.Nonempty := ⟨k, hk⟩
    letI : Algebra (Sec (π ≫ q) (({k} : Finset (Fin d)).inf c.C)) (Sec (π ≫ q) (S.inf c.C)) :=
      (secRes (π ≫ q) (Finset.inf_mono (Finset.singleton_subset_iff.2 hk))).toRingHom.toAlgebra
    refine away_of_equiv (S' := Sec (π ≫ q) (S.inf c.C)) (b {k} hk1).toRingEquiv (b S hS).toRingEquiv
      (fun x => hb1 {k} S _ hk1 hS x) _ ?_
    have he : (b {k} hk1).toRingEquiv (∏ j ∈ S, (b {k} hk1).symm (rs (inf_le_C c (Finset.mem_singleton_self k)) (c.u k j))) =
        ∏ j ∈ S, rs (inf_le_C c (Finset.mem_singleton_self k)) (c.u k j) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => AlgEquiv.apply_symm_apply _ _
    exact he ▸ chart_loc c S k hk
end GlobalTheory.CompanionTheory.ChartBijOf

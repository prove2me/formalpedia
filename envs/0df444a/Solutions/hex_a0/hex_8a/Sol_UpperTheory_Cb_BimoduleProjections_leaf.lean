-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.leaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:32:26.63693+00:00
-- url     : https://prove2.me/submissions/10402e3e-6b61-44cd-9220-9ab3a348cd09

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_c4.hex_1a.Thm_UpperTheory_Cb_BimoduleProjections_Same_symm
import Theorems.hex_6f.hex_f3.Thm_UpperTheory_Cb_BimoduleProjections_Same_trans
import Theorems.hex_50.hex_1d.Thm_UpperTheory_Cb_BimoduleProjections_sq_zero
import Theorems.hex_49.hex_92.Thm_UpperTheory_Cb_BimoduleProjections_sq_bij
import Theorems.hex_e1.hex_a2.Thm_UpperTheory_Cb_BimoduleProjections_sub_iff
import Theorems.hex_ac.hex_9f.Thm_UpperTheory_Cb_BimoduleProjections_bm_fst
import Theorems.hex_2e.hex_ba.Thm_UpperTheory_Cb_BimoduleProjections_bm_snd
import Theorems.hex_a1.hex_fe.Thm_UpperTheory_Cb_BimoduleProjections_fib_fst
import Theorems.hex_c0.hex_dc.Thm_UpperTheory_Cb_BimoduleProjections_fib_snd
import Theorems.hex_e6.hex_ee.Thm_UpperTheory_Cb_BimoduleProjections_same_of
import Theorems.hex_c5.hex_48.Thm_UpperTheory_Cb_BimoduleProjections_unit_of
import Theorems.hex_56.hex_2c.Thm_UpperTheory_Cb_BimoduleProjections_range_comp_sub
import Theorems.hex_55.hex_bf.Thm_UpperTheory_Cb_BimoduleProjections_same_all
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_d4.hex_c2.Thm_LateralTheory_Fin_SHInv_etale_purely_inseparable_extension_cohomology_invariant_in_henselizati
import Theorems.hex_90.hex_20.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_sch_iso
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_fst
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_snd
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.fib_fst
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.fib_snd

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
namespace UpperTheory.Cb.BimoduleProjections
theorem _root_.solution : LeafSpec := by
  intro hy q _ k _ hq i B Y0 Y1 _ b V p g hp hg Ω _ _ s hs C0 C1 c0 γ u0 u1 P0 P1 hc A _ t hA ht
  obtain ⟨-, -, -, -, -, -, -, a9, -, -, -, b2, b3, -, -, -, -, -, -, -, -, -, -, -, -, e2, e3⟩ := hy
  have := hp.1
  have := hg.1
  have hA' := hA
  obtain ⟨hHL, hsc⟩ := hA'
  have hqA : IsUnit (q : A) := unit_of hq b t
  let res : Sp (IsLocalRing.ResidueField A) ⟶ Sp A := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  have hqκ : IsUnit (q : IsLocalRing.ResidueField A) := unit_of hq b (res ≫ t)
  haveI : IsPurelyInseparable (IsLocalRing.ResidueField A) (AlgebraicClosure (IsLocalRing.ResidueField A)) :=
    (isSepClosed_iff_isPurelyInseparable_algebraicClosure _ _).mp hsc
  let alg : Sp (AlgebraicClosure (IsLocalRing.ResidueField A)) ⟶ Sp (IsLocalRing.ResidueField A) :=
    Spec.map (CommRingCat.ofHom (algebraMap (IsLocalRing.ResidueField A) (AlgebraicClosure (IsLocalRing.ResidueField A))))
  have s1 : Same q i p g t (res ≫ t) :=
    same_of p g t res (e2 q A hA hqA (pullback.snd p t) i) (e2 q A hA hqA (pullback.snd (g ≫ p) t) i)
      (e2 q A hA hqA (𝟙 _) i)
  have s2 : Same q i p g (res ≫ t) (alg ≫ res ≫ t) :=
    same_of p g (res ≫ t) alg (LateralTheory.Fin.SHInv.etale_purely_inseparable_extension_cohomology_invariant_in_henselizati a9 b2 b3 q _ _ hqκ (pullback.snd p (res ≫ t)) i)
      (LateralTheory.Fin.SHInv.etale_purely_inseparable_extension_cohomology_invariant_in_henselizati a9 b2 b3 q _ _ hqκ (pullback.snd (g ≫ p) (res ≫ t)) i)
      (LateralTheory.Fin.SHInv.etale_purely_inseparable_extension_cohomology_invariant_in_henselizati a9 b2 b3 q _ _ hqκ (𝟙 _) i)
  have hx : Set.range (alg ≫ res ≫ t) ⊆ V := range_comp_sub alg _ (range_comp_sub res t ht)
  have s3 : Same q i p g s (alg ≫ res ≫ t) := same_all e2 e3 hq b p g V hp hg s _ hs hx
  have S : Same q i p g s t := s3.trans (s2.symm.trans s1.symm)
  let e0 := P0.isoPullback
  let e1 := P1.isoPullback
  have b0 : ∀ m, Function.Bijective (pl q i e0.hom m) := LateralTheory.KummerTheory.AlgExtPf.eqv_sch_iso _ _
  have b1 : ∀ m, Function.Bijective (pl q i e1.hom m) := LateralTheory.KummerTheory.AlgExtPf.eqv_sch_iso _ _
  have bi : ∀ m, Function.Bijective (pl q i (𝟙 (Sp Ω)) m) := LateralTheory.KummerTheory.AlgExtPf.eqv_sch_iso _ _
  have hsq : e1.hom ≫ fibMap g p s = γ ≫ e0.hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, fib_fst, e0, e1, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc, hc]
    · simp only [Category.assoc, fib_snd, e0, e1, IsPullback.isoPullback_hom_snd]
  have hsn : e1.hom ≫ pullback.snd (g ≫ p) s = (γ ≫ c0) ≫ 𝟙 _ := by
    simp only [Category.comp_id, e1, IsPullback.isoPullback_hom_snd]
  refine ⟨fun m h => (S.1 m).1 ((sub_iff q i m e0.hom (b0 m)).2 h), fun m h => (S.2.1 m).1 ?_, fun h => S.2.2.1 ?_⟩
  · exact (sq_zero q i m e1.hom e0.hom _ _ hsq (b1 m) (b0 m)).2 h
  · exact (sq_bij q i 0 e1.hom (𝟙 _) _ _ hsn (b1 0) (bi 0)).2 h
end UpperTheory.Cb.BimoduleProjections

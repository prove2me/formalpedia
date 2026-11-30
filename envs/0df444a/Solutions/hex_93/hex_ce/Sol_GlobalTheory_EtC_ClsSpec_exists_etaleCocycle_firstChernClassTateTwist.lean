-- Prove2me | solution 1 for GlobalTheory.EtC.ClsSpec.exists_etaleCocycle_firstChernClassTateTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:19:36.037341+00:00
-- url     : https://prove2.me/submissions/05257911-6a79-439d-90b0-b5c01e7831e6

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Theorems.hex_7a.hex_1a.Thm_GlobalTheory_EtC_ClsSpec_res_zero
import Theorems.hex_48.hex_65.Thm_GlobalTheory_EtC_ClsSpec_res_add
import Theorems.hex_c7.hex_a1.Thm_GlobalTheory_EtC_ClsSpec_res_sub
import Theorems.hex_12.hex_35.Thm_GlobalTheory_EtC_ClsSpec_smap_zero
import Theorems.hex_2b.hex_cb.Thm_GlobalTheory_EtC_ClsSpec_smap_add
import Theorems.hex_a6.hex_19.Thm_GlobalTheory_EtC_ClsSpec_smap_sub
import Theorems.hex_9c.hex_8e.Thm_GlobalTheory_EtC_ClsSpec_res_map
import Theorems.hex_64.hex_5c.Thm_GlobalTheory_EtC_ClsSpec_face_res
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
import Theorems.hex_21.hex_44.Thm_GlobalTheory_EtC_ClsSpec_loc_and
import Theorems.hex_e3.hex_af.Thm_GlobalTheory_EtC_ClsSpec_sep
import Theorems.hex_2c.hex_13.Thm_GlobalTheory_EtC_ClsSpec_exists_single
import Theorems.hex_5b.hex_e2.Thm_GlobalTheory_EtC_ClsSpec_ev_add
import Theorems.hex_c8.hex_99.Thm_P2M_GlobalTheory_EtC_ClsSpec___eq_zero_ada308ec5345
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_EtC_ClsSpec_root_loc
import Theorems.hex_ba.hex_1e.Thm_GlobalTheory_EtC_ClsSpec_exists_d_family
import Theorems.hex_10.hex_c9.Thm_GlobalTheory_EtC_ClsSpec_exists_two_family
import Theorems.hex_23.hex_dc.Thm_GlobalTheory_EtC_ClsSpec_face_face
import Theorems.hex_17.hex_45.Thm_GlobalTheory_EtC_ClsSpec_lineUnit_res
import Theorems.hex_f5.hex_11.Thm_GlobalTheory_EtC_ClsSpec_lineUnit_face
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_4d.hex_a7.Thm_GlobalTheory_EtC_loc_and
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.ClsSpec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.ClsSpec
theorem _root_.solution {q : ℕ} {t : ∀ U : Scheme.{0}, (Γ(U, ⊤))ˣ → Sec ((res _ (tw q 1)).X 0) U} [NeZero q] (ht : IsKum q t)
    {E : Spc} (hE : Inv q E) (L : E ⟶ ofCat (glCat 1)) :
    ∃ γ : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 1)) 2,
    (∀ (U : Scheme.{0}) (x : Sx E 0 U), ev γ.1 0 2 (by simp) U x = 0) ∧
    (∀ (U : Scheme.{0}) (x : Sx E 1 U) (v : (Γ(U, ⊤))ˣ), v ^ q = lineUnit L x →
      ev γ.1 1 1 (by simp) U x = Sec.map ((res _ (tw q 1)).d 0 1) (t U v)) ∧
    ∀ (U : Scheme.{0}) (x : Sx E 2 U) (v w : (Γ(U, ⊤))ˣ), v ^ q = lineUnit L (x.face 2) →
      w ^ q = lineUnit L (x.face 0) →
      ev γ.1 2 0 (by simp) U x = t U v + t U w - t U (v * w) := by
  have hq₁ : ∀ (U : Scheme.{0}) (_ : Sx E 1 U), IsUnit (q : Γ(U, ⊤)) := fun U x => hE U ⟨x.face 0⟩
  have hq₂ : ∀ (U : Scheme.{0}) (_ : Sx E 2 U), IsUnit (q : Γ(U, ⊤)) := fun U x => hq₁ U (x.face 0)
  have hf : ∀ (i : Fin 3) (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E 2 U),
      lineUnit L ((x.res g).face i) = umap g (lineUnit L (x.face i)) := fun i V U g x => by rw [← face_res, lineUnit_res]
  obtain ⟨b, hb, hd, hv⟩ := exists_d_family ht hq₁ (fun U x => lineUnit L x) (fun V U g x => lineUnit_res L g x)
  obtain ⟨e, he, hw⟩ := exists_two_family ht hq₂ (fun U x => lineUnit L (x.face 2)) (fun U x => lineUnit L (x.face 0))
    (hf 2) (hf 0)
  have h₂ : ∀ (U : Scheme.{0}) (y : Sx E 2 U),
      Sec.map ((res _ (tw q 1)).d 0 1) (e U y) = b U (y.face 0) - b U (y.face 1) + b U (y.face 2) := by
    intro U y
    refine sep (loc_mono (loc_and (root_loc (hq₂ U y) (lineUnit L (y.face 2))) (root_loc (hq₂ U y) (lineUnit L (y.face 0)))) ?_)
    rintro V g ⟨⟨v, h⟩, w, h'⟩
    rw [← hf] at h h'
    rw [res_map, res_add, res_sub, he, hb, hb, hb, face_res, face_res, face_res, hw V _ v w h h', hv V _ v h, hv V _ w h',
      hv V _ (v * w) (by rw [mul_pow, h, h', lineUnit_face]), smap_sub, smap_add]
    abel
  have h₃ : ∀ (U : Scheme.{0}) (y : Sx E 3 U),
      e U (y.face 0) - e U (y.face 1) + e U (y.face 2) - e U (y.face 3) = 0 := by
    intro U y
    have hU := hq₂ U (y.face 0)
    refine sep (loc_mono (loc_and (root_loc hU (lineUnit L ((y.face 3).face 2)))
      (loc_and (root_loc hU (lineUnit L ((y.face 0).face 2))) (root_loc hU (lineUnit L ((y.face 0).face 0))))) ?_)
    rintro V g ⟨⟨u, h⟩, ⟨v, h'⟩, w, h''⟩
    rw [← hf, face_res] at h h' h''
    rw [res_sub, res_add, res_sub, he, he, he, he, face_res, face_res, face_res, face_res, res_zero]
    generalize y.res g = z at h h' h'' ⊢
    have e₁ : (z.face 1).face 0 = (z.face 0).face 0 := face_face z _ _ _ _ (by decide)
    have e₂ : (z.face 1).face 2 = (z.face 3).face 1 := face_face z _ _ _ _ (by decide)
    have e₃ : (z.face 2).face 2 = (z.face 3).face 2 := face_face z _ _ _ _ (by decide)
    have e₄ : (z.face 2).face 0 = (z.face 0).face 1 := face_face z _ _ _ _ (by decide)
    have e₅ : (z.face 3).face 0 = (z.face 0).face 2 := face_face z _ _ _ _ (by decide)
    rw [hw V _ v w h' h'', hw V (z.face 1) (u * v) w (by rw [e₂, lineUnit_face, e₅, mul_pow, h, h']) (by rw [e₁, h'']),
      hw V (z.face 2) u (v * w) (by rw [e₃, h]) (by rw [e₄, lineUnit_face, mul_pow, h', h'']),
      hw V (z.face 3) u v h (by rw [e₅, h']), mul_assoc]
    abel
  obtain ⟨α, a₁, a₂⟩ := exists_single (I := res _ (tw q 1)) (n := 2) 1 1 (by simp) b hb
  obtain ⟨β, b₁, b₂⟩ := exists_single (I := res _ (tw q 1)) (n := 2) 2 0 (by simp) e he
  have c₀ : ∀ p s h U x, p ≠ 1 → p ≠ 2 → ev (α + β) p s h U x = 0 := fun p s h U x h₁ h₂ => by
    rw [ev_add, a₂ _ _ _ _ _ h₁, b₂ _ _ _ _ _ h₂, add_zero]
  have c₁ : ∀ h U x, ev (α + β) 1 1 h U x = b U x := fun h U x => by
    rw [ev_add, a₁, b₂ _ _ _ _ _ (by decide), add_zero]
  have c₂ : ∀ h U x, ev (α + β) 2 0 h U x = e U x := fun h U x => by
    rw [ev_add, b₁, a₂ _ _ _ _ _ (by decide), zero_add]
  have hs : (3 : ℤ).negOnePow = -1 := rfl
  refine ⟨Cocycle.mk (α + β) 3 rfl (δ_eq_zero (m := 3) rfl _ (fun U x => ?_) (fun U p s t hs' ht' x => ?_)),
    fun U x => c₀ 0 2 _ U x (by decide) (by decide), fun U x v h => (c₁ _ U x).trans (hv U x v h),
    fun U x v w h h' => (c₂ _ U x).trans (hw U x v w h h')⟩
  · rw [c₀ _ _ _ _ _ (by decide) (by decide), smap_zero]
  · match p with
    | 0 =>
      obtain rfl : s = 1 := by omega
      obtain rfl : t = 2 := by omega
      rw [Finset.sum_eq_zero fun i _ => by rw [c₀ _ _ _ _ _ (by decide) (by decide), smul_zero], smul_zero, add_zero]
      exact (congrArg _ (c₁ _ U x)).trans (hd U x)
    | 1 =>
      obtain rfl : s = 0 := by omega
      obtain rfl : t = 1 := by omega
      rw [Fin.sum_univ_three, c₁, c₁, c₁, c₂, h₂, hs]
      simp
      abel
    | 2 =>
      obtain rfl : t = 0 := by omega
      rw [Fin.sum_univ_four, c₂, c₂, c₂, c₂, c₀ _ _ _ _ _ (by decide) (by decide), smap_zero, zero_add]
      convert smul_zero _
      rw [← h₃ U x]
      norm_num
      abel
    | p + 3 =>
      rw [c₀ _ _ _ _ _ (by omega) (by omega), smap_zero, zero_add,
        Finset.sum_eq_zero fun i _ => by rw [c₀ _ _ _ _ _ (by omega) (by omega), smul_zero], smul_zero]
end GlobalTheory.EtC.ClsSpec

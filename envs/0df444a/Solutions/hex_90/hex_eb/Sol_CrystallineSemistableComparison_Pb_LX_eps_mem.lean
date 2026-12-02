-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.LX.eps_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:11:52.769264+00:00
-- url     : https://prove2.me/submissions/d3063f59-0d96-4037-a94f-f4dcdcf9bd68

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_46.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExactA
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_00.hex_c7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExactC
import Theorems.hex_fe.hex_34.Thm_CrystallineSemistableComparison_Pb_LX_inU_map_c
import Theorems.hex_3f.hex_49.Thm_CrystallineSemistableComparison_Pb_LX_lj_comp
import Theorems.hex_69.hex_54.Thm_CrystallineSemistableComparison_Pb_LX_sO_u
import Theorems.hex_ad.hex_80.Thm_CrystallineSemistableComparison_Pb_LX_ub_congr
import Theorems.hex_b8.hex_8f.Thm_P2M_CrystallineSemistableComparison_Pb_LX_az_f__3f4d71931af8
import Theorems.hex_cd.hex_f9.Thm_CrystallineSemistableComparison_Pb_LX_vv_spec
import Theorems.hex_f4.hex_76.Thm_CrystallineSemistableComparison_Pb_LX_gamma_specMap
import Theorems.hex_df.hex_bd.Thm_CrystallineSemistableComparison_Pb_LX_liftA_yx_change
import Theorems.hex_34.hex_49.Thm_GlobalTheory_CompanionTheory_ConeZcls_exists_unit_lift
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_CompanionTheory_ConeZcls_pt_map
import Theorems.hex_4a.hex_ab.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_isUnit
import Theorems.hex_46.hex_63.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_mul
import Theorems.hex_7b.hex_42.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_nat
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.ConeZcls (ub ub_mul ub_nat ub_isUnit exists_unit_lift pt_map)
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LX
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {N : ℕ}
  (i : X ⟶ PSpace K N) {m e : ℕ} (y : Fin m → MvPolynomial (Fin (N + 1)) K) (hy : ∀ k, (y k).IsHomogeneous e) (s : ℕ)
variable {D : E.LineData X}
namespace CrystallineSemistableComparison.Pb.LX
theorem _root_.solution (hD : IsTautologicalLineAt D N i) (Λ : CLiftK (wU q i y s).ι D) (k : Fin m) {c c' : (wU q i y s).FullSubcategory}
    (φ : c ⟶ c') (hk : InU (uy i y k) c.obj) (hk' : InU (uy i y k) c'.obj) :
    (((show c'.obj.Bˣ from Λ.w φ) ^ e * vv i y hy s hD Λ k c' hk' *
        (Units.map (show c.obj ⟶ c'.obj from (wU q i y s).ι.map φ).φ.toMonoidHom (vv i y hy s hD Λ k c hk))⁻¹ :
          c'.obj.Bˣ) : c'.obj.B) - 1 ∈ c'.obj.J := by
  set f : c.obj ⟶ c'.obj := (wU q i y s).ι.map φ with hf
  set Q := Ideal.quotientMap c'.obj.J f.φ f.hle with hQ
  have hj : InU (wch i (jc i y s c)) c.obj := hjc i y s c
  have hj' : InU (wch i (jc i y s c')) c'.obj := hjc i y s c'
  have hjT : InU (wch i (jc i y s c)) c'.obj := inU_map_c f hj
  have hpt : Spec.map (CommRingCat.ofHom Q) ≫ pt c.obj = pt c'.obj := pt_map f

  have h1 : (Spec.map (CommRingCat.ofHom Q) ≫ Λ.p c) ≫ D.f = Λ.p c' ≫ D.f := by
    rw [Category.assoc, Λ.hp, Λ.hp]; exact hpt
  have ew : Ideal.Quotient.mk c'.obj.J ((show c'.obj.Bˣ from Λ.w φ) : c'.obj.B) =
      ub (D := D) (Spec.map (CommRingCat.ofHom Q) ≫ Λ.p c) (Λ.p c') h1 := Λ.hw φ h1

  have h2 : (Spec.map (CommRingCat.ofHom Q) ≫ (az i c.obj _ hj ≫ sO i hD (jc i y s c))) ≫ D.f =
      (Spec.map (CommRingCat.ofHom Q) ≫ Λ.p c) ≫ D.f := by
    simp only [Category.assoc, az_f']
    rw [Λ.hp]
    rfl
  have eA : Q (((AU i y s hD Λ c : (c.obj.B ⧸ c.obj.J)ˣ)) : c.obj.B ⧸ c.obj.J) =
      ub (D := D) (Spec.map (CommRingCat.ofHom Q) ≫ (az i c.obj _ hj ≫ sO i hD (jc i y s c)))
        (Spec.map (CommRingCat.ofHom Q) ≫ Λ.p c) h2 :=
    (ub_nat Q _ _ _ h2).symm

  have h3 : (Spec.map (CommRingCat.ofHom Q) ≫ (az i c.obj _ hj ≫ sO i hD (jc i y s c))) ≫ D.f =
      (az i c'.obj _ hj' ≫ sO i hD (jc i y s c')) ≫ D.f := by
    simp only [Category.assoc, az_f']
    exact hpt
  have h4 : (az i c'.obj _ hj' ≫ sO i hD (jc i y s c')) ≫ D.f = Λ.p c' ≫ D.f := by
    rw [az_f, Λ.hp]
    rfl
  have hcoc : ub (D := D) _ _ h2 * ub (D := D) _ _ h1 = ub (D := D) _ _ h3 * ub (D := D) _ _ h4 := by
    rw [ub_mul, ub_mul]

  have h5 : (Spec.map (CommRingCat.ofHom Q) ≫ az i c.obj _ hj) ≫ pullback.fst _ _ = az i c'.obj _ hj' ≫ pullback.fst _ _ := by
    rw [Category.assoc]
    unfold az
    rw [pullback.lift_fst, pullback.lift_fst, hpt]
  have h3' : ((Spec.map (CommRingCat.ofHom Q) ≫ az i c.obj _ hj) ≫ sO i hD (jc i y s c)) ≫ D.f =
      (az i c'.obj _ hj' ≫ sO i hD (jc i y s c')) ≫ D.f := by
    rw [Category.assoc]; exact h3
  have eR : ub (D := D) _ _ h3 = lj i c'.obj _ hjT (ratio K N (jc i y s c) (jc i y s c')) := by
    rw [ub_congr (Category.assoc _ _ _).symm rfl h3 h3']
    unfold ub
    rw [sO_u i hD _ _ _ _ h5 h3']
    have e6 : (Spec.map (CommRingCat.ofHom Q) ≫ az i c.obj _ hj) ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom (lj i c'.obj _ hjT)) := by
      rw [Category.assoc]
      unfold az
      rw [pullback.lift_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun ψ => Spec.map (CommRingCat.ofHom ψ)) (lj_comp i f _ hj hjT).symm
    rw [e6]
    exact gamma_specMap _ _

  have hY : lj i c'.obj _ hjT (yx y hy (jc i y s c) k) =
      lj i c'.obj _ hj' (yx y hy (jc i y s c') k) * lj i c'.obj _ hjT (ratio K N (jc i y s c) (jc i y s c')) ^ e :=
    liftA_yx_change (pt c'.obj ≫ i) y hy (jc i y s c) (jc i y s c') k hjT hj'
  have eY : Q (lj i c.obj _ hj (yx y hy (jc i y s c) k)) = lj i c'.obj _ hjT (yx y hy (jc i y s c) k) :=
    (RingHom.congr_fun (lj_comp i f _ hj hjT) _).symm

  have key : Ideal.Quotient.mk c'.obj.J ((show c'.obj.Bˣ from Λ.w φ) : c'.obj.B) ^ e * μ i y hy s hD Λ k c' =
      Q (μ i y hy s hD Λ k c) := by
    set U := Units.map Q.toMonoidHom (AU i y s hD Λ c) with hU
    have hUv : (U : c'.obj.B ⧸ c'.obj.J) = ub (D := D) _ _ h2 := eA
    set A' := AU i y s hD Λ c' with hA'
    have hA'v : (A' : c'.obj.B ⧸ c'.obj.J) = ub (D := D) _ _ h4 := rfl
    set W := Ideal.Quotient.mk c'.obj.J ((show c'.obj.Bˣ from Λ.w φ) : c'.obj.B) with hWdef
    set R := lj i c'.obj _ hjT (ratio K N (jc i y s c) (jc i y s c')) with hR
    have hc : (U : c'.obj.B ⧸ c'.obj.J) * W = R * A' := by
      rw [hUv, hA'v, ew, ← eR]; exact hcoc
    have hW : W = ((U⁻¹ : (c'.obj.B ⧸ c'.obj.J)ˣ) : c'.obj.B ⧸ c'.obj.J) * (R * A') := by
      rw [← hc, ← mul_assoc, Units.inv_mul, one_mul]
    have hQμ : Q (μ i y hy s hD Λ k c) = lj i c'.obj _ hjT (yx y hy (jc i y s c) k) *
        (((U⁻¹ : (c'.obj.B ⧸ c'.obj.J)ˣ) : c'.obj.B ⧸ c'.obj.J)) ^ e := by
      unfold μ
      rw [map_mul, eY, Units.val_pow_eq_pow_val, map_pow]
      rfl
    rw [hQμ]
    unfold μ
    rw [← hA', hY, hW, Units.val_pow_eq_pow_val]
    have hA : (A' : c'.obj.B ⧸ c'.obj.J) ^ e * ((A'⁻¹ : (c'.obj.B ⧸ c'.obj.J)ˣ) : c'.obj.B ⧸ c'.obj.J) ^ e = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    calc (((U⁻¹ : (c'.obj.B ⧸ c'.obj.J)ˣ) : c'.obj.B ⧸ c'.obj.J) * (R * A')) ^ e *
          (lj i c'.obj _ hj' (yx y hy (jc i y s c') k) * ((A'⁻¹ : (c'.obj.B ⧸ c'.obj.J)ˣ) : c'.obj.B ⧸ c'.obj.J) ^ e)
        = lj i c'.obj _ hj' (yx y hy (jc i y s c') k) * R ^ e * ((U⁻¹ : (c'.obj.B ⧸ c'.obj.J)ˣ) : c'.obj.B ⧸ c'.obj.J) ^ e *
          ((A' : c'.obj.B ⧸ c'.obj.J) ^ e * ((A'⁻¹ : (c'.obj.B ⧸ c'.obj.J)ˣ) : c'.obj.B ⧸ c'.obj.J) ^ e) := by ring
      _ = _ := by rw [hA, mul_one]

  have hv := vv_spec i y hy s hD Λ k c hk
  have hv' := vv_spec i y hy s hD Λ k c' hk'
  have hfv : Ideal.Quotient.mk c'.obj.J
      ((Units.map f.φ.toMonoidHom (vv i y hy s hD Λ k c hk) : c'.obj.Bˣ) : c'.obj.B) = Q (μ i y hy s hD Λ k c) := by
    rw [← hv]; rfl
  have hinv : Ideal.Quotient.mk c'.obj.J
      (((Units.map f.φ.toMonoidHom (vv i y hy s hD Λ k c hk))⁻¹ : c'.obj.Bˣ) : c'.obj.B) * Q (μ i y hy s hD Λ k c) = 1 := by
    rw [← hfv, ← map_mul, Units.inv_mul, map_one]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero, Units.val_mul, Units.val_mul,
    Units.val_pow_eq_pow_val, map_mul, map_mul, map_pow, hv', key, mul_comm]
  exact hinv
end CrystallineSemistableComparison.Pb.LX

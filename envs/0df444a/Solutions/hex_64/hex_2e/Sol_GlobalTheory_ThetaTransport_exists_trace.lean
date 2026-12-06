-- Prove2me | solution 1 for GlobalTheory.ThetaTransport.exists_trace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:43:47.281396+00:00
-- url     : https://prove2.me/submissions/02b868a0-4e8b-4e09-815a-3141fe6aca3f

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_6a.hex_68.Thm_GlobalTheory_ThetaTrace_act_val
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_ThetaTrace_exists_isActOf
import Theorems.hex_64.hex_e6.Thm_GlobalTheory_ThetaTrace_exists_isDescLift
import Theorems.hex_bc.hex_06.Thm_GlobalTheory_ThetaTrace_sv_sum
import Theorems.hex_b3.hex_cd.Thm_GlobalTheory_ThetaTransport_descends_ker
import Theorems.hex_5d.hex_b9.Thm_GlobalTheory_ThetaTransport_exists_sec_of_invariant
import Theorems.hex_5b.hex_fa.Thm_GlobalTheory_ThetaTransport_reps_mul
import Theorems.hex_34.hex_21.Thm_GlobalTheory_ThetaTransport_sum_reps_eq
import Theorems.hex_b7.hex_54.Thm_GlobalTheory_ThetaTransport_term_transl
import Theorems.hex_7e.hex_72.Thm_P2M_GlobalTheory_ThetaTrace_prod_iso__761635fd6d33
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_6f.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_translPt_eq
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
end General
end GlobalTheory.ThetaTrace
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
end General
end GlobalTheory.ThetaTrace
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
section Kernel
variable {A} {T : Over S}
end Kernel
end General
end GlobalTheory.ThetaTrace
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport
open GlobalTheory.CechPic GlobalTheory.HeckePoint GlobalTheory.HeckeCompare GlobalTheory.HeckePointLaw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {x x' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} {p : ℕ}
variable {β : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ ((p : ℤ) ^ 2))} {s : LB.Sec (PPx x)}
  {s₁ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk x))}
theorem solution (h : IsLinHom Ψ) [Etale Ψ] [QuasiCompact Ψ] [Surjective Ψ] (hβ : β.IsGen)
    (hs : IsMulPull _ Xo.univ.t.PP p s s₁)
    (hst : ∀ a ∈ transKer _ Ψ, a ≫ Xo.univ.t.act.act H.w0 ∈ transKer _ Ψ) {n : ℕ}
    {c : Fin n → (Over.mk x ⟶ Xo.univ.t.G)} (hc : IsRepsModTors (transKer _ Ψ) p c) :
    ∃ s' : LB.Sec (PPx x'), ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx x) (z : Z) (J), Good Xo.univ.t.PP.L z J →
      sv _ Xo.univ.t.PP s' (r ≫ Ψ) z J = ∑ i, ((val β (r ≫ (translT _ (c i)).left) z J)⁻¹).val *
        sv _ Xo.univ.t.PP s₁ (r ≫ (translT _ (c i)).left) z J := by
  choose U hU' hU using fun i => exists_isDescLift hβ (hc.1 i)
  choose F hF using fun i => exists_isActOf (U i) s₁
  obtain rfl : c = fun i => (U i).pt := funext fun i => (hU' i).symm
  let t := SecM.toSec Xo.univ.t.G (∑ i, SecM.ofSec Xo.univ.t.G (F i))
  have ht : ∀ j, t.f j = ∑ i, (F i).f j := fun j => by
    show (∑ i, SecM.ofSec _ (F i) : SecM _ Xo.univ.t.PP.L _ _).1 j = _
    rw [Submodule.coe_sum, Finset.sum_apply]; rfl
  obtain ⟨u, hu⟩ := exists_sec Xo.univ.t.PP.isLB (φ' := fun _ : Fin 1 => Ψ ≫ (snd (Over.mk x') Xo.univ.t.G).left)
    (ε' := fun _ => 1) (fun V _ h => by
      refine (prod_sum₂ (K := Fin 1) (K' := Fin 2) (U := V) _ (Fin.prod_univ_one _)
        (prod_neg _ _ (prod_iso' h))).trans ?_
      rw [Fin.prod_univ_one]
      simp only [Sum.elim_inl, zpow_one, Category.id_comp, mul_inv, inv_inv, mul_inv_cancel_left])
    (pullMulSec (L := Xo.univ.t.PP.L) (φ := fun _ : Fin 1 => (snd (Over.mk x) Xo.univ.t.G).left)
      (ε := fun _ => (p : ℤ) ^ 2) t (𝟙 _) (LB.invGen _ _ _ β) (invGen_isGen _ _ _ _ hβ))
  have hu' : ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx x) (z : Z) (J), Good Xo.univ.t.PP.L z J →
      sval u r z J = ∑ i, ((val β (r ≫ (translT _ (U i).pt).left) z J)⁻¹).val *
        sv _ Xo.univ.t.PP s₁ (r ≫ (translT _ (U i).pt).left) z J := fun Z r z J hJ => by
    refine (hu _ r z J hJ).trans ((sval_pullMulSec _ _ _ _ _ z hJ).trans ?_)
    rw [val_inv, Category.comp_id]
    refine (congrArg (· * _) (sv_sum ht r z hJ)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_val (hF i) r z hJ, (hU i).val r z hJ, mul_right_comm, ← Units.val_mul, mul_right_comm, mul_inv_cancel,
      _root_.one_mul]
  obtain ⟨s', hs'⟩ := exists_sec_of_invariant Xo.univ.t.PP.isLB
    (fun _ : Fin 1 => (snd (Over.mk x') Xo.univ.t.G).left) (fun _ => 1) Ψ
    (fun a : transKer Xo.univ.t.G Ψ => (translT _ a.1).left) (fun a => a.2) (descends_ker h) u fun a y J hJ => by
      rw [hu' _ _ y J hJ, hu' _ _ y J hJ]
      have e := sum_reps_eq (reps_mul hc a.2) hc (fun b => ((val β (𝟙 _ ≫ (translT _ b).left) y J)⁻¹).val *
        sv _ Xo.univ.t.PP s₁ (𝟙 _ ≫ (translT _ b).left) y J) (term_transl h hβ hs hst (𝟙 _) y hJ)
      refine Eq.trans ?_ e
      simp only [translT_mul, Over.comp_left, Category.id_comp]
  exact ⟨s', fun Z r z J hJ => (hs' Z r z J hJ).trans (hu' Z r z J hJ)⟩

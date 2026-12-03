-- Prove2me | solution 1 for GlobalTheory.UU.SchurComp.proportional_raw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:01.852665+00:00
-- url     : https://prove2.me/submissions/5b3cc342-67f2-4248-9203-a65a5a494369

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFLinear
import Definitions.hex_05.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ChainVal
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProportionalField
import Definitions.hex_c4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProportionalRaw
import Theorems.hex_62.hex_f2.Thm_GlobalTheory_UU_SchurComp_gs_top_pull
import Theorems.hex_ac.hex_21.Thm_GlobalTheory_UU_SchurComp_sec_ext
import Theorems.hex_80.hex_7d.Thm_GlobalTheory_UU_SchurComp_sval_eq_zero
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_UU_SchurComp_eq_zero_of_sval
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_UU_SchurComp_sval_sum
import Theorems.hex_dd.hex_5d.Thm_GlobalTheory_UU_SchurComp_exists_phi
import Theorems.hex_93.hex_11.Thm_GlobalTheory_UU_SchurComp_phiRaw_val
import Theorems.hex_66.hex_7a.Thm_GlobalTheory_UU_SchurComp_exists_shift
import Theorems.hex_0f.hex_e1.Thm_GlobalTheory_UU_SchurComp_shift_eq_zero
import Theorems.hex_21.hex_25.Thm_GlobalTheory_UU_SchurComp_phi_shift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_f4.hex_f3.Thm_GlobalTheory_UU_ExpLin_sval_comb
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_cb.hex_14.Thm_GlobalTheory_UU_SchurComp_proportional
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_b0.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_phi
import Theorems.hex_78.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_trF_eq
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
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
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.SchurComp
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.UU.SchurComp
theorem _root_.solution (hG : GlobalFnsSt) {k : Type} [CommRing k] (iso : k ≃+* F) {A : Type} [CommGroup A] [Finite A]
    {E : Type} [AddCommGroup E] [Module k E] (e : A → A → kˣ) (Φ : A → (E ≃ₗ[k] E))
    (hdim : Module.finrank k E ^ 2 = Nat.card A)
    (hmul : ∀ a b, ∃ c : kˣ, ∀ v, Φ (a * b) v = (c : k) • Φ a (Φ b v))
    (hcomm : ∀ a b v, Φ a (Φ b v) = (e a b : k) • Φ b (Φ a v)) (hnd : ∀ a, (∀ b, e a b = 1) → a = 1)
    {N : ℕ} (hN0 : N ≠ 0) (m : {g : GtPtF D F // GtTors D N g} → A) (hm : Function.Injective m)
    (hc : Nat.card A ≤ N ^ D.rank * Nat.card {g : GtPtF D F // GtTors D N g}) {n : ℕ}
    (hn : N ^ D.rank * n ≤ Module.finrank k E) (x : E → Raw D F N)
    (hlin : ∀ c v v' β j, (x (c • v + v') β).f j = DegPre.constBF D F (iso c) _ * (x v β).f j + (x v' β).f j)
    (hinj : Function.Injective x)
    (hw1 : ∀ χ v, ∃ v', ∀ β, (∃ mu, β = χ + N • mu) ∧ x v' β = x v β ∨
      (¬ ∃ mu, β = χ + N • mu) ∧ ∀ j, (x v' β).f j = 0)
    (hw2 : ∀ χ : D.X, ∃ mu v j, (x v (χ + N • mu)).f j ≠ 0)
    (hw3 : ∀ χ, (∃ v j, (x v χ).f j ≠ 0) → ∀ v, (∀ β, (¬ ∃ mu, β = χ + N • mu) → ∀ j, (x v β).f j = 0) →
      (∀ j, (x v χ).f j = 0) → v = 0)
    (hbas : ∀ β, ∃ b : Fin n → LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F β) (DegPre.famε N)),
      ∀ s : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F β) (DegPre.famε N)), ∃ c : Fin n → F,
        ∀ j, s.f j = ∑ i, DegPre.constBF D F (c i) _ * (b i).f j)
    (hphi : ∀ g : {g : GtPtF D F // GtTors D N g}, ∃ w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F g.1.b) (DegPre.lineε N)), w.IsGen ∧
      ∀ v, PhiRaw D F N 0 g.1 w (x v) (x (Φ (m g) v)))
    (α mu : D.X) (u : LB.Gen (LB.LinComb D.P.L (DegPre.deltaφ D F N α mu) (DegPre.deltaε N))) (hu : u.IsGen)
    (hS : ∃ v j, (x v α).f j ≠ 0) : ∃ a : F, ∀ v z J, Good D.P.L z J → sval (x v (α + N • mu)) (𝟙 _) z J =
      gs (𝟙 _) z ⊤ (DegPre.constBF D F a ⊤) * (sval (x v α) (DegPre.trF D F mu).left z J * (val u (𝟙 _) z J).val) := by
  let Sn : AddSubgroup D.X := (nsmulAddMonoidHom N).range
  have hcK : Nat.card (D.X ⧸ Sn) = N ^ D.rank := AddSubgroup.index_range_nsmul D.X N
  have : Finite (D.X ⧸ Sn) := Nat.finite_of_card_ne_zero (hcK ▸ pow_ne_zero _ hN0)
  have hcl : ∀ β χ : D.X, (QuotientAddGroup.mk χ : D.X ⧸ Sn) = QuotientAddGroup.mk β ↔ ∃ mu, χ = β + N • mu :=
    fun β χ => by
      rw [eq_comm, QuotientAddGroup.eq]
      exact exists_congr fun mu => eq_neg_add_iff_add_eq.trans eq_comm
  obtain ⟨cs, hcs, hcs'⟩ : ∃ cs : F →+* Γ((DegPre.BF D F).left, ⊤),
      (∀ c W, DegPre.constBF D F c W = ((DegPre.BF D F).left.presheaf.map (homOfLE le_top).op).hom (cs c)) ∧
      ∀ c z, gs (DegPre.trF D F mu).left z ⊤ (cs c) = gs (𝟙 _) z ⊤ (cs c) :=
    ⟨(fst (TF (R := R) F) D.P.A).left.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom, fun _ _ => rfl,
      fun c z => by
        refine (gs_top_pull _ _ _ _).trans (Eq.trans ?_ (gs_top_pull _ _ _ _).symm)
        rw [Category.id_comp, ← Over.comp_left, trF_eq, tr_fst]⟩
  simp only [hcs] at hlin hbas ⊢
  obtain ⟨io, hio⟩ : ∃ io : k →+* Vals D.P.L (DegPre.BF D F).left, ∀ c p, io c p = gs (𝟙 _) p.1 ⊤ (cs (iso c)) :=
    ⟨(germs D.P.L (DegPre.BF D F).left).comp (cs.comp iso.toRingHom), fun _ _ => rfl⟩
  obtain ⟨ex, hexv⟩ : ∃ ex : D.X → E → Vals D.P.L (DegPre.BF D F).left,
    ∀ β v p, ex β v p = sval (x v β) (𝟙 _) p.1 p.2.1 := ⟨fun β v p => _, fun _ _ _ => rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : E → Vals D.P.L (DegPre.BF D F).left, ∀ v p, f₁ v p =
    sval (x v α) (DegPre.trF D F mu).left p.1 p.2.1 * (val u (𝟙 _) p.1 p.2.1).val := ⟨fun v p => _, fun _ _ => rfl⟩
  have hz : ∀ β v, ex β v = 0 ↔ ∀ j, (x v β).f j = 0 := fun β v =>
    ⟨fun h => eq_zero_of_sval D.P.isLB fun y J hJ => (hexv β v ⟨y, J, hJ⟩).symm.trans (congrFun h ⟨y, J, hJ⟩),
      fun h => funext fun p => (hexv β v p).trans (sval_eq_zero h _ _ _)⟩
  have hsupp : ∀ β, (∃ v j, (x v β).f j ≠ 0) ↔ ∃ v, ex β v ≠ 0 := fun β =>
    exists_congr fun v => (not_forall.symm.trans (not_congr (hz β v)).symm)
  have hex : ∀ β c v v', ex β (c • v + v') = io c * ex β v + ex β v' := fun β c v v' => funext fun p => by
    rw [Pi.add_apply, Pi.mul_apply, hexv, hexv, hexv, hio]
    exact ExpLin.sval_comb _ (hlin c v v' β) _ _ p.2.2
  have hex0 : ∀ β, ex β 0 = 0 := fun β => by
    have := hex β 1 0 0
    rw [map_one, _root_.one_mul, one_smul, add_zero] at this
    exact left_eq_add.1 this
  have hbas' : ∀ β, ∃ b : Fin n → Vals D.P.L (DegPre.BF D F).left,
      ∀ (s : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F β) (DegPre.famε N))) (y : Vals D.P.L (DegPre.BF D F).left),
        (∀ p, y p = sval s (𝟙 _) p.1 p.2.1) → ∃ c : Fin n → k, y = ∑ i, io (c i) * b i := fun β => by
    obtain ⟨b, hb⟩ := hbas β
    refine ⟨fun i p => sval (b i) (𝟙 _) p.1 p.2.1, fun s y hy => ?_⟩
    obtain ⟨c, hc⟩ := hb s
    refine ⟨fun i => iso.symm (c i), funext fun p => ?_⟩
    rw [Finset.sum_apply, hy, sval_sum (fun i => cs (c i)) hc _ _ p.2.2]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.mul_apply, hio, iso.apply_symm_apply]
  obtain ⟨b, hb⟩ := hbas' (α + N • mu)
  obtain ⟨a, ha⟩ := proportional (iso.toMulEquiv.isField (Field.toIsField F)) e Φ hdim hmul hcomm hnd
    (K := D.X ⧸ Sn) m hm (hcK ▸ hc) (hcK ▸ hn) io QuotientAddGroup.mk ex hex
    (fun v hv => hinj (funext fun β => sec_ext fun j => ((hz _ _).1 (hv β) j).trans ((hz _ _).1 (hex0 β) j).symm))
    (fun k v => by
      obtain ⟨χ, rfl⟩ := QuotientAddGroup.mk_surjective k
      obtain ⟨v', H⟩ := hw1 χ v
      refine ⟨v', fun β => ⟨fun hβ => ?_, fun hβ => (hz _ _).2 ?_⟩⟩
      · rcases H β with ⟨-, h'⟩ | ⟨h', -⟩
        · exact funext fun p => by rw [hexv, hexv, h']
        · exact absurd ((hcl _ _).1 hβ) h'
      · rcases H β with ⟨h', -⟩ | ⟨-, h'⟩
        · exact absurd ((hcl _ _).2 h') hβ
        · exact h')
    (fun k => by
      obtain ⟨χ, rfl⟩ := QuotientAddGroup.mk_surjective k
      obtain ⟨ν, h⟩ := hw2 χ
      exact ⟨_, (hcl _ _).2 ⟨ν, rfl⟩, (hsupp _).1 h⟩)
    (fun β hβ v h h' => hw3 β ((hsupp _).2 hβ) v (fun χ hχ => (hz _ _).1 (h χ (mt (hcl _ _).1 hχ))) ((hz _ _).1 h'))
    (fun β => (hbas' β).imp fun b hb v => hb _ _ (hexv β v))
    (fun g β v hv => funext fun p => by
      obtain ⟨w, hw, H⟩ := hphi g
      obtain ⟨r, hr, hc⟩ := exists_phi hG g.2 w hw β
      rw [hexv, phiRaw_val (H v) hr hc _ _ p.2.2, sval_eq_zero ((hz _ _).1 hv), zero_mul, Pi.zero_apply])
    α (α + N • mu) ((hsupp _).1 hS) f₁
    (fun c v v' => funext fun p => by
      rw [Pi.add_apply, Pi.mul_apply, hf₁, hf₁, hf₁, hio, ExpLin.sval_comb _ (hlin c v v' α) _ _ p.2.2, hcs', add_mul,
        _root_.mul_assoc])
    (fun v => ⟨fun h => funext fun p => (hexv _ _ p).trans (shift_eq_zero u hu _
        (fun z J hJ => (hf₁ v ⟨z, J, hJ⟩).symm.trans (congrFun h ⟨z, J, hJ⟩)) _ _ p.2.2),
      fun h => funext fun p => by rw [hf₁, sval_eq_zero ((hz _ _).1 h), zero_mul, Pi.zero_apply]⟩)
    b (fun v => by
      obtain ⟨s₁, h₁⟩ := exists_shift u hu (x v α)
      exact hb s₁ _ fun p => by rw [hf₁, h₁ _ _ _ _ p.2.2, Category.id_comp])
    (fun v => hb _ _ (hexv _ v))
    (fun g v v' h => funext fun p => by
      obtain ⟨w, hw, H⟩ := hphi g
      rw [hexv, hf₁]
      exact phi_shift hG g.2 hw u hu (H v) (H v') (fun z J hJ =>
        (hexv _ _ ⟨z, J, hJ⟩).symm.trans ((congrFun h ⟨z, J, hJ⟩).trans (hf₁ _ ⟨z, J, hJ⟩))) _ _ p.2.2)
  refine ⟨iso a, fun v z J hJ => ?_⟩
  have := congrFun (ha v) ⟨z, J, hJ⟩
  rw [Pi.mul_apply, hexv, hf₁, hio] at this
  exact this.trans (congrArg (· * _) (gs_res (𝟙 _) z (V := ⊤) le_top trivial _).symm)
end GlobalTheory.UU.SchurComp

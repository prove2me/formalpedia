-- Prove2me | solution 1 for UpperTheory.V.Pr.niceIrrE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:15:01.789432+00:00
-- url     : https://prove2.me/submissions/733d75df-abb2-4d11-99f6-605b3ed6dfa6

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_9f.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NiceSep
import Definitions.hex_77.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IrrNormal
import Definitions.hex_1e.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_TwoDim
import Definitions.hex_21.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CharpolyFlag
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Definitions.hex_f2.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NiceIrrE
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_58.hex_de.Thm_UpperTheory_V_Fr_loc_rho
import Theorems.hex_5e.hex_6e.Thm_UpperTheory_V_Fr_o1
import Theorems.hex_8b.hex_87.Thm_UpperTheory_V_Fr_typeE
import Theorems.hex_45.hex_f2.Thm_UpperTheory_V_Pr_irrNormal
import Theorems.hex_c4.hex_81.Thm_UpperTheory_V_Pr_niceSep
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix Polynomial IsLocalRing UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Pr
private lemma charpoly_block_three {A : Type} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A) (h : IsBlockDiagFinThree M) :
    M.charpoly = (X - C (M 1 1)) * (M.submatrix ![0, 2] ![0, 2]).charpoly := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [submatrix_corners_three, Matrix.charpoly, det_fin_three, det_fin_two]
  simp [charmatrix_apply, h1, h2, h3, h4]
  ring
private lemma mid_eq {D κ : Type} [Field κ] (m : D → Matrix (Fin 3) (Fin 3) κ) (h : ∀ g, IsBlockDiagFinThree (m g))
    (ψ : Fin 3 → D → κ) (ho : ∀ g, ordProd m ψ g = 0) : ∃ i, ∀ g, m g 1 1 = ψ i g := by
  by_contra hc
  push Not at hc
  choose g hg using hc
  have h0 := congrFun (congrFun (ho g) 1) 1
  obtain ⟨a1, a2, a3, a4⟩ := h (g 0)
  obtain ⟨b1, b2, b3, b4⟩ := h (g 2)
  simp [ordProd, List.ofFn_succ, Matrix.mul_apply, Fin.sum_univ_three, a2, a3, b1, b4, sub_eq_zero] at h0
  rcases h0 with h0 | h0 | h0
  · exact hg 0 h0
  · exact hg 1 h0
  · exact hg 2 h0
private lemma core {G D κ k A : Type} [Group G] [Group D] [Field κ] [IsAlgClosed κ] [Field k] [CommRing A]
    (m : G →* Matrix (Fin 3) (Fin 3) A) (h : ∀ g, IsBlockDiagFinThree (m g)) (φ : A →+* κ) (hφ : Function.Injective φ)
    (hirr : MatIrr (⊤ : Subgroup G) fun g => ((m g).map φ).submatrix ![0, 2] ![0, 2])
    (red : A →+* k) (χ : Fin 2 → G →* kˣ) (h0 : ∀ g, red (m g 0 0) = χ 0 g) (h2 : ∀ g, red (m g 2 2) = χ 1 g)
    (h02 : ∀ g, red (m g 0 2) * red (m g 2 0) = 0) (ι : D →* G) (ψ : Fin 3 → D →* κˣ)
    (hch : ∀ g, ((m (ι g)).map φ).charpoly = chPoly ψ g)
    (ho : ∀ g, ordProd (fun s => (m (ι s)).map φ) (fun i s => (ψ i s : κ)) g = 0)
    (U : Subgroup G) [U.Normal] (hs : ∃ g, ι g ∈ U ∧ ∀ a b, a ≠ b → ψ a g ≠ ψ b g)
    (hχ : ∃ g, χ 0 (ι g) ≠ χ 1 (ι g)) :
    MatIrr U fun g => ((m g).map φ).submatrix ![0, 2] ![0, 2] := by
  have hb : ∀ g, IsBlockDiagFinThree ((m g).map φ) := fun g => by
    obtain ⟨h1, h2, h3, h4⟩ := h g
    simp [IsBlockDiagFinThree, h1, h2, h3, h4]
  obtain ⟨i, hi⟩ := mid_eq _ (fun s => hb (ι s)) _ ho
  let σ : G →* GL (Fin 2) κ := (corner ((φ.mapMatrix : Matrix (Fin 3) (Fin 3) A →+* _).toMonoidHom.comp m) hb).toHomUnits
  have hσ : gm σ = fun g => ((m g).map φ).submatrix ![0, 2] ![0, 2] := rfl
  rw [← hσ] at hirr ⊢
  refine irrNormal G κ k A 2 Nat.prime_two σ hirr φ red χ hφ (fun g => ?_) D ι (fun a => ψ (i.succAbove a))
    (fun g => ?_) U (fun a b hab => ?_) ?_
  · refine ⟨((m g).submatrix ![0, 2] ![0, 2]).charpoly, ?_, ?_⟩
    · rw [← Matrix.charpoly_map]; rfl
    · rw [← Matrix.charpoly_map]
      simp only [submatrix_corners_three, Matrix.charpoly, det_fin_two, chPoly, Fin.prod_univ_two]
      simp [charmatrix_apply, h0, h2, mul_eq_zero.1 (h02 g)]
  · have e := hch g
    rw [charpoly_block_three _ (hb _), hi, chPoly, Fin.prod_univ_succAbove _ i] at e
    exact mul_left_cancel₀ (X_sub_C_ne_zero _) e
  · obtain ⟨g, hg, hg'⟩ := hs
    exact ⟨g, hg, hg' _ _ fun e => hab (Fin.succAbove_right_injective e)⟩
  · obtain ⟨g, hg⟩ := hχ
    exact ⟨0, 1, g, hg⟩
end UpperTheory.V.Pr
end

set_option autoImplicit false
open Matrix Polynomial IsLocalRing UpperTheory.V.U3 UpperTheory.V.Fr
open Matrix Polynomial IsLocalRing UpperTheory.V UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Pr
namespace UpperTheory.V.Pr
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [UpperTheory.V.Fr.IsCoef l O] [Algebra ℤ_[l] O] (F : UpperTheory.V.Fr.Frame l (IsLocalRing.ResidueField O)) (T : UpperTheory.V.Pr.Setup F 3) (x : Ideal T.S.A) (L : T.S.Loc x) (y : UpperTheory.V.W.Point T.r) (j : L.R →ₐ[O] y.A), IsLocalHom j → UpperTheory.V.Pr.Nice L.ρ (RingHom.ker j) → UpperTheory.V.W.mat y.ρ = T.K.tw (L.ρ.map (j : L.R →+* y.A)) → y.ψ = T.K.twψ (L.ρ.map (j : L.R →+* y.A)) → L.ρ.TE (RingHom.ker j) → ∀ U : Subgroup T.G.G₀, IsOpen (U : Set T.G.G₀) → UpperTheory.V.U3.MatIrr (U ⊓ T.G.G') fun g => (UpperTheory.V.W.mat (UpperTheory.V.W.pushRep (algebraMap y.Fr y.Fb) y.ρF) g).submatrix ![0, 2] ![0, 2] := by
  intro l _ O _ _ _ _ _ F T x L y j hj hN hρ hψ hE U hU
  have hj' : IsLocalHom (j : L.R →+* y.A) := ⟨hj.map_nonunit⟩
  obtain ⟨-, hbar, hid, htri⟩ := loc_rho T.ok T.n23 T.S x L
  have hO : IsLocalHom (algebraMap O L.R) := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h1 := ha.map j
    rw [AlgHom.commutes, PowerSeries.isUnit_iff_constantCoeff] at h1
    have h2 : residue O a = 0 := (residue_eq_zero_iff a).2 hna
    have h3 : PowerSeries.constantCoeff (algebraMap O y.A a) = algebraMap (ResidueField O) y.K (residue O a) := by
      rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C, IsScalarTower.algebraMap_apply O (ResidueField O) y.K]
      rfl
    rw [h3, h2, map_zero] at h1
    exact not_isUnit_zero h1
  have hb := (hbar (ResidueField.map (algebraMap O L.R)) fun a => ResidueField.map_residue _ _).1
  set φ : y.A →+* y.Fb := (algebraMap y.Fr y.Fb).comp (algebraMap y.A y.Fr) with hφ
  have hφi : Function.Injective φ := (algebraMap y.Fr y.Fb).injective.comp (IsFractionRing.injective y.A y.Fr)
  set ρ := L.ρ.map (j : L.R →+* y.A) with hρd
  set f : T.S.A →+* y.Fb := φ.comp ((j : L.R →+* y.A).comp (L.ι : T.S.A →+* L.R)) with hf
  have hfρ : T.S.u.map f = ρ.map φ := rfl
  have hker : RingHom.ker f = L.im (RingHom.ker j) := by
    ext a
    simp only [hf, RingHom.mem_ker, Space.Loc.im, Ideal.mem_comap, RingHom.comp_apply, map_eq_zero_iff _ hφi]
    rfl
  have hTE : T.S.u.TE (RingHom.ker f) := by
    rw [hker]
    obtain ⟨a, b, c⟩ := hid (RingHom.ker j)
    exact ⟨⟨fun h => hE.1.1 (a.2 h), fun h => hE.1.2 (b.2 h)⟩, rfl, c.1 hE.2.2⟩
  have hirr := typeE T.ok T.S y.Fb f hTE
  have hodd : ∀ g a b, Odd (w 3 a - w 3 b) → ρ.r g a b = 0 := fun g a b h =>
    hE.2.2 (Ideal.subset_span ⟨g, a, b, h, rfl⟩)
  have hV : Nonempty T.G.Vl := by
    rw [T.K.e.nonempty_congr]
    by_contra hc
    rw [not_nonempty_iff] at hc
    have := T.big.1
    simp [Frame.d] at this
  obtain ⟨v⟩ := hV
  have hfi : U.FiniteIndex := by
    haveI : CompactSpace T.G.G₀ :=
      isCompact_iff_compactSpace.1 (T.G.η.ker.isClosed_of_isOpen T.G.η_open).isCompact
    haveI := U.quotient_finite_of_isOpen hU
    exact Subgroup.finiteIndex_of_finite_quotient
  have hU' : IsOpen (U.normalCore : Set T.G.G₀) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hU))
  obtain ⟨g₁, hg₁, hfree⟩ := niceSep l O F 3 T x L y j hj hN hρ hψ _ hU' v
  haveI : T.G.G'.Normal := MonoidHom.normal_ker _
  let lam : T.G.Gv v →* F.Gv (T.K.e v) := (T.K.lam v).toMulEquiv.toMonoidHom
  have hlam : ∀ s, T.K.π (T.G.φ v s) = F.loc0 _ (lam s) := fun s => (T.K.lam_loc v s).symm
  let k' : ResidueField O →+* ResidueField y.A :=
    (ResidueField.map (j : L.R →+* y.A)).comp (ResidueField.map (algebraMap O L.R))
  have hres : ∀ z : L.R, residue y.A (j z) = ResidueField.map (j : L.R →+* y.A) (residue L.R z) := fun z =>
    (ResidueField.map_residue (j : L.R →+* y.A) z).symm
  have key := core (ρ.r.comp T.K.π)
    (fun g => ⟨hodd _ _ _ (by decide), hodd _ _ _ (by decide), hodd _ _ _ (by decide), hodd _ _ _ (by decide)⟩) φ hφi
    (fun W hW => hirr W fun g _ u hu => by
      obtain ⟨g', rfl⟩ := T.K.π_surj g
      exact hW g' trivial u hu)
    (residue y.A) (fun a => W.pushCh k' (((F.Ψ.comp F.del.ker.subtype).comp T.K.π) ^ w 3 (![0, 2] a)))
    (fun g => (hres _).trans (congrArg _ (hb (T.K.π g) 0))) (fun g => (hres _).trans (congrArg _ (hb (T.K.π g) 2)))
    (fun g => by
      by_cases hx : T.S.u.triP ≤ x
      · have h1 : L.ρ.r (T.K.π g) 2 0 ∈ maximalIdeal L.R := by
          have := hx (Ideal.subset_span ⟨T.K.π g, 2, 0, by decide, rfl⟩)
          rw [← L.lies] at this
          exact this
        refine mul_eq_zero_of_right _ ((hres _).trans ?_)
        rw [(residue_eq_zero_iff _).2 h1, map_zero]
      · have h1 : L.ρ.r (T.K.π g) 0 2 ∈ maximalIdeal L.R :=
          (htri hx).2 (Ideal.subset_span ⟨T.K.π g, 0, 2, by decide, rfl⟩)
        refine mul_eq_zero_of_left ((hres _).trans ?_) _
        rw [(residue_eq_zero_iff _).2 h1, map_zero])
    (T.G.φ v) (fun i => ((ρ.map φ).ψ (T.K.e v) i).comp lam)
    (fun g => by
      have h := congrArg (Polynomial.map f) (o1 T.ok T.n23 T.S (T.K.e v) (lam g))
      rw [← Matrix.charpoly_map, Polynomial.map_prod] at h
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at h
      rw [MonoidHom.comp_apply, hlam]
      exact h)
    (fun g => by
      have h := (ρ.map φ).ord (T.K.e v) fun i => lam (g i)
      simp only [MonoidHom.comp_apply, hlam]
      exact h)
    (U.normalCore ⊓ T.G.G') ⟨g₁, hg₁, fun a b hab e => hfree a b hab 1 one_pos (by
      have e1 : φ (ρ.ψ (T.K.e v) a (lam g₁)) = φ (ρ.ψ (T.K.e v) b (lam g₁)) := congrArg Units.val e
      have e2 : ρ.ψ (T.K.e v) a (lam g₁) = ρ.ψ (T.K.e v) b (lam g₁) := Units.ext (hφi e1)
      have e3 : y.ψ v a g₁ = y.ψ v b g₁ := by
        rw [hψ]
        exact congrArg (· * _) e2
      simp only [e3])⟩
    (by
      obtain ⟨g, hg⟩ := T.ok.f3 (T.K.e v)
      obtain ⟨s, rfl⟩ := (T.K.lam v).surjective g
      refine ⟨s, fun e => hg ?_⟩
      have e1 : k' ((F.Ψ (T.K.π (T.G.φ v s)) ^ w 3 0 : (ResidueField O)ˣ) : ResidueField O) =
          k' ((F.Ψ (T.K.π (T.G.φ v s)) ^ w 3 2 : (ResidueField O)ˣ) : ResidueField O) := congrArg Units.val e
      have e2 := Units.ext (k'.injective e1)
      rw [hlam, show w 3 0 = 1 by decide, show w 3 2 = -1 by decide, zpow_one, _root_.zpow_neg_one] at e2
      rw [sq]
      exact mul_eq_one_iff_eq_inv.2 e2)
  intro Y hW
  refine key Y fun g hg u hu => ?_
  have h1 := hW g ⟨U.normalCore_le hg.1, hg.2⟩ u hu
  have h2 : (W.mat (W.pushRep (algebraMap y.Fr y.Fb) y.ρF) g).submatrix ![0, 2] ![0, 2] =
      φ (T.K.κA y.A g) • (((ρ.r.comp T.K.π) g).map φ).submatrix ![0, 2] ![0, 2] := by
    ext a b
    show φ (UpperTheory.V.W.mat y.ρ g _ _) = _
    rw [hρ]
    exact map_mul φ _ _
  simp only [h2, smul_mulVec] at h1
  exact (Y.smul_mem_iff (((T.K.κA y.A g).isUnit.map φ).ne_zero)).1 h1
end UpperTheory.V.Pr

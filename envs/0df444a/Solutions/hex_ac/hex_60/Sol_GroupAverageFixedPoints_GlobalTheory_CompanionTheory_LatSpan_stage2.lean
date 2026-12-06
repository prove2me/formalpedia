-- Prove2me | solution 1 for GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.stage2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:08:46.201896+00:00
-- url     : https://prove2.me/submissions/abdc72ed-1523-4e02-9c95-316d58393786

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Definitions.hex_d3.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NMjT
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SemilinearExtensionBases
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisTensor
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_6a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsFurther
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
import Theorems.hex_6c.hex_64.Thm_Formalism_IndefR_Arith_FormsL_mem_typeP
import Theorems.hex_a4.hex_74.Thm_GlobalTheory_Proof_FractionFieldEmbeddingCompat_embW_eq_of_tie
import Theorems.hex_f9.hex_87.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_isKsForm_of_iso
import Theorems.hex_6c.hex_7c.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_lift_comm
import Theorems.hex_87.hex_43.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_lift_eq_sum
import Theorems.hex_11.hex_5d.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_span_image_good
import Theorems.hex_b8.hex_c9.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_stage1
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroupAverageFixedPoints
noncomputable section
open scoped TensorProduct
open Module NumberField
noncomputable section
open scoped TensorProduct
open Module NumberField
noncomputable section
open scoped TensorProduct
open Module NumberField
open GroupAverageFixedPoints.GlobalTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
open GlobalTheory.IndefiniteRowSideFullHecke.SemilinearExtensionBases GlobalTheory.IndefiniteRowSideFullHecke.FractionalBaseInclusion Formalism.BasicNotions Formalism.IndefR.NX Formalism.IndefR.Arith
variable {D : D7} {c : NChoice D} {w : D.what₂.places.Pl}
attribute [local instance] algKK
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
theorem solution (ht : NChTie D c) {Gp : Type} [Group Gp] [Fintype Gp] (I : Gp ≃* G0g D.nd)
    (S : RatDat D.ntw) (j : ℕ)
    {Ks' WL' : Type} [Field Ks'] [NumberField Ks'] [Algebra Ks' D.what₂.LL] [AddCommGroup WL'] [Module D.what₂.LL WL']
    [Module Ks' WL'] [IsScalarTower Ks' D.what₂.LL WL'] [Module (𝓞 D.what₂.LL) WL'] [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL WL']
    [Module (𝓞 Ks') WL'] [IsScalarTower (𝓞 Ks') Ks' WL']
    {W' : (D.what₂.LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W' σ)] [∀ σ, InnerProductSpace ℂ (W' σ)]
    (A' : FormsL D.what₂.LL Ks' WL' W' Gp) (fi : FormsIso (S.A j) A') (hks' : A'.IsKsForm)
    (hgeq : ∀ s, I (fi.eG s) = S.eG s)
    (rho : RhoStab S j) (chi : ChiInLL0 S j)
    (eF : D.nexp.Fm (c.twI w) j (c.sd w) ≃ₗ[FractionRing (D.ntw.O (c.twI w))] Fm S (c.twI w) j (c.sd w))
    (hact : ∀ g x, eF (D.nexp.actG (c.twI w) j (c.sd w) g x) = actG S (c.twI w) j (c.sd w) rho chi g (eF x))
    (eC : Gp → D.what₂.LL) (heC : ∀ h, eC h = (D.nexp.eLL0 (I h) : D.what₂.LL))
    (P0 : Subgroup Gp) (ψ : P0 →* D.what₂.LLˣ) (hlvl : ∀ g, g ∈ P0 ↔ I g ∈ D.nexp.U)
    (hpsi : ∀ (u : P0) (hu : I (u : Gp) ∈ D.nexp.U), ∃ x : D.LL0, (x : D.what₂.LL) = ((ψ u : D.what₂.LLˣ) : D.what₂.LL) ∧
      ((D.nexp.psiU (c.twI w) (c.sd w) ⟨I (u : Gp), hu⟩ : (FractionRing (D.ntw.O (c.twI w)))ˣ) : FractionRing (D.ntw.O (c.twI w))) =
        fracBase D (c.twI w) (embSide D (c.twI w) (c.sd w) x)) :
    ∃ e : S.WL j →ₛₗ[c.embW w] FractionRing (c.Oe w) ⊗[D.ntw.O (c.twI w)] D.nexp.Fm (c.twI w) j (c.sd w),
      (∀ (n : ℕ) (a : Fin n → D.what₂.LL) (f : Fin n → FmK S j),
        e (∑ k, a k • (show ↥(S.A j).WK from f k).1) =
          ∑ k, c.embW w (a k) ⊗ₜ[D.ntw.O (c.twI w)] eF.symm ((1 : KB S (c.twI w) (c.sd w)) ⊗ₜ[S.Ks] f k)) ∧
      Submodule.span (FractionRing (c.Oe w)) ((fun y => e (fi.e.symm y)) '' (A'.Wgood P0 ψ eC : Set WL')) =
        ((NForms.V0 D (c.twI w) j (c.sd w)).restrictScalars (D.ntw.O (c.twI w))).baseChange (FractionRing (c.Oe w)) := by
  classical
  obtain ⟨e, h1, h2, h3, h4⟩ := stage1 (w := w) ht j S (isKsForm_of_iso fi hks') rho chi eF hact
  refine ⟨e, h3, ?_⟩
  letI : Fintype P0 := Fintype.ofFinite _
  letI : Fintype (G0g D.nd) := Fintype.ofEquiv Gp I.toEquiv
  let Fh : G0g D.nd →* Module.End (FractionRing (D.ntw.O (c.twI w))) (D.nexp.Fm (c.twI w) j (c.sd w)) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (D.nexp.actG (c.twI w) j (c.sd w))
  let aF : Gp →* Module.End (FractionRing (D.ntw.O (c.twI w))) (D.nexp.Fm (c.twI w) j (c.sd w)) :=
    Fh.comp I.toMonoidHom
  let aL : Gp → Module.End D.what₂.LL WL' := fun h => ((A'.chi h)⁻¹ : D.what₂.LLˣ).val • A'.ρ h
  let φ : P0 →* D.nexp.U :=
    { toFun := fun p => ⟨I p, (hlvl _).1 p.2⟩
      map_one' := Subtype.ext (map_one I)
      map_mul' := fun a b => Subtype.ext (map_mul I (a : Gp) (b : Gp)) }
  let tF : P0 →* (FractionRing (D.ntw.O (c.twI w)))ˣ := (D.nexp.psiU (c.twI w) (c.sd w)).comp φ
  let cF : Gp → FractionRing (D.ntw.O (c.twI w)) := fun h => (D.nexp.eAlg (c.twI w) (c.sd w)).coeff (I h)
  have hEq : grp aF cF = NForms.eG D (c.twI w) j (c.sd w) := by
    unfold NForms.eG
    rw [lift_eq_sum]
    exact Fintype.sum_equiv I.toEquiv _ _ fun h => rfl
  let f : WL' →ₛₗ[c.embW w] FractionRing (c.Oe w) ⊗[D.ntw.O (c.twI w)] D.nexp.Fm (c.twI w) j (c.sd w) :=
    e.comp fi.e.symm.toLinearMap
  have key := span_image_good (O := D.ntw.O (c.twI w)) (K := FractionRing (D.ntw.O (c.twI w)))
    (K'' := FractionRing (c.Oe w)) (c.embW w) f (h1.comp fi.e.symm.injective) ?_ aF aL ?_ P0 ψ tF ?_ eC cF ?_ ?_ ?_
    (NForms.V0 D (c.twI w) j (c.sd w)) ?_ (A'.Wgood P0 ψ eC) ?_
  · exact key
  · rw [eq_top_iff, ← h2]
    refine Submodule.span_mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨fi.e x, by simp [f]⟩
  · intro h y
    have hs : fi.eG (fi.eG.symm h) = h := MulEquiv.apply_symm_apply _ _
    have k1 : fi.e.symm (aL h y) = ((((S.A j).chi (fi.eG.symm h))⁻¹ : D.what₂.LLˣ).val) •
        (S.A j).ρ (fi.eG.symm h) (fi.e.symm y) := by
      apply fi.e.injective
      rw [LinearEquiv.apply_symm_apply, map_smul, fi.rho, hs, LinearEquiv.apply_symm_apply, ← fi.chi, hs]
      rfl
    have k2 := h4 (fi.eG.symm h) (fi.e.symm y)
    rw [← hgeq, hs, ← k1] at k2
    exact k2
  · intro u
    obtain ⟨x, hx1, hx2⟩ := hpsi u ((hlvl _).1 u.2)
    rw [← hx1, GlobalTheory.Proof.FractionFieldEmbeddingCompat.embW_eq_of_tie ht w x, ← hx2]
    rfl
  · intro h
    rw [heC, GlobalTheory.Proof.FractionFieldEmbeddingCompat.embW_eq_of_tie ht w]
    change _ = fracExt c w ((D.nexp.eAlg (c.twI w) (c.sd w)).coeff (I h))
    rw [D.nexp.eAlg_def]
    rfl
  · rw [hEq]
    unfold NForms.eG
    rw [← map_mul, D.nexp.eAlg_idem]
  · intro u
    rw [hEq]
    exact lift_comm Fh _ (D.nexp.eAlg_central _ _) _
  · intro x
    rw [hEq]
    have hy : ∀ y, y ∈ NForms.Fm0 D (c.twI w) j (c.sd w) ↔
        ∀ u : P0, aF (u : Gp) y = ((tF u : (FractionRing (D.ntw.O (c.twI w)))ˣ) : FractionRing (D.ntw.O (c.twI w))) • y := by
      intro y
      rw [NForms.Fm0, Submodule.mem_iInf]
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      constructor
      · intro h u
        exact h (φ u)
      · intro h u
        have hu : I.symm (u : G0g D.nd) ∈ P0 := (hlvl _).2 (by simp)
        have h5 := h ⟨_, hu⟩
        have e5 : φ ⟨_, hu⟩ = u := Subtype.ext (I.apply_symm_apply _)
        change D.nexp.actG (c.twI w) j (c.sd w) ((φ ⟨_, hu⟩ : D.nexp.U) : G0g D.nd) y =
          ((D.nexp.psiU (c.twI w) (c.sd w) (φ ⟨_, hu⟩) : (FractionRing (D.ntw.O (c.twI w)))ˣ) :
            FractionRing (D.ntw.O (c.twI w))) • y at h5
        rw [e5] at h5
        exact h5
    simp only [NForms.V0, Submodule.mem_map, hy]
  · intro x
    have hsum : (∑ g, eC g • aL g) = A'.eOp eC :=
      Finset.sum_congr rfl fun g _ => (mul_smul _ _ _).symm
    rw [hsum]
    change x ∈ A'.typeP P0 ψ ∧ x ∈ LinearMap.range (A'.eOp eC) ↔ _
    refine and_congr ?_ Iff.rfl
    rw [FormsL.mem_typeP]
    refine forall_congr' fun p => ?_
    constructor
    · intro h
      change ((A'.chi (p : Gp))⁻¹ : D.what₂.LLˣ).val • A'.ρ (p : Gp) x = _
      rw [h, smul_smul, ← Units.val_mul, inv_mul_cancel_left]
    · intro h
      have h' : ((A'.chi (p : Gp))⁻¹ : D.what₂.LLˣ).val • A'.ρ (p : Gp) x = ((ψ p : D.what₂.LLˣ) : D.what₂.LL) • x := h
      calc A'.ρ (p : Gp) x = (A'.chi (p : Gp)).val • (((A'.chi (p : Gp))⁻¹ : D.what₂.LLˣ).val • A'.ρ (p : Gp) x) := by
            rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
        _ = _ := by rw [h', smul_smul, Units.val_mul]

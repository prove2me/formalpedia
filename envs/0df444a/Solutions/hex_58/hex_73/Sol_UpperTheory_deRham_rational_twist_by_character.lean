-- Prove2me | solution 1 for UpperTheory.deRham_rational_twist_by_character
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:56:52.772528+00:00
-- url     : https://prove2.me/submissions/8e2c45ad-b85e-4f85-93f7-89bb5b549b6b

import Definitions.hex_d1.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
import Definitions.hex_a2.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_WdDefs
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharAbove
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_61.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepERankOne
import Definitions.hex_e8.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterTwistPotentiallySemistable
import Definitions.hex_94.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamCharacterTwistIffLocalEmbedding
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_df.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DeRhamRationalTwistByCharacter
import Theorems.hex_44.hex_8a.Thm_GlobalTheory_Published_DeRhamPotSemistable_isPstAt
import Theorems.hex_0d.hex_5b.Thm_GlobalTheory_RowTie_EigTwist_eig_lpChar
import Theorems.hex_61.hex_f7.Thm_GlobalTheory_TwistAbove_twist_above
import Theorems.hex_d5.hex_e9.Thm_GlobalTheory_TwistBridgeDR_twGL_eq
import Theorems.hex_06.hex_92.Thm_GlobalTheory_TwistParamAbove_wdAt_twist
import Theorems.hex_67.hex_54.Thm_GlobalTheory_WeilDeligne_WD_charPol_monic
import Theorems.hex_e3.hex_23.Thm_GlobalTheory_WeilDeligne_WD_charPol_natDegree
import Theorems.hex_7c.hex_98.Thm_UpperTheory_V_Loc_tiedP
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.WeilDeligne GlobalTheory.Pst Polynomial Module Matrix UpperTheory.V.W UpperTheory.V.Hi
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
private theorem charPol_lpChar {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {B : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver B w} {n : ℕ} (x y : WD h) (s : Weil h)
    (α : Fin n → ℂ) (c : ℂ) (hx : x.charPol s = ∏ j, (X - C (α j))) (hy : y.charPol s = X - C c) :
    (x.lpChar y).charPol s = ∏ j, (X - C (α j * c)) := by
  have hd : y.lpDim = 1 := by rw [← WD.charPol_natDegree y s, hy, natDegree_X_sub_C]
  have hc : y.eig s = {c} := by
    change (y.charPol s).roots = _
    rw [hy, roots_X_sub_C]
  have h1 := GlobalTheory.RowTie.EigTwist.eig_lpChar x y s hd c hc
  change ((x.lpChar y).charPol s).roots = (x.charPol s).roots.map _ at h1
  have h2 : (x.charPol s).roots = Finset.univ.val.map α := by
    rw [hx, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map α), Multiset.map_map]
    rfl
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (WD.charPol_monic (x.lpChar y) s), h1, h2, Multiset.map_map,
    Multiset.map_map]
  rfl
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.WeilDeligne GlobalTheory.Pst Polynomial Module Matrix UpperTheory.V.W UpperTheory.V.Hi
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
theorem solution :
    GlobalTheory.Published.DeRhamPotSemistable → ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 F)} (h : IsPlaceOver A w) {n : ℕ} (r r' : ↥(Dec (F := F) A) →* GL (Fin n) (Qbar l)) (μ : ↥(Dec (F := F) A) →* (Qbar l)ˣ), Continuous r → Continuous r' → Continuous μ → (∀ g, (r' g : Matrix (Fin n) (Fin n) (Qbar l)) = (μ g : Qbar l) • (r g : Matrix (Fin n) (Fin n) (Qbar l))) → ∀ (HT : (F →+* Qbar l) → Multiset ℤ) (c : (F →+* Qbar l) → ℤ) (α : Fin n → ↥(Weil h) → ℂ) (β : ↥(Weil h) → ℂ), DRat ι h r HT (fun s => ∏ j, (X - C (α j s))) → DRat ι h (GlobalTheory.TripleGal.rk1 μ) (fun τ => {c τ}) (fun s => X - C (β s)) → DRat ι h r' (fun τ => (HT τ).map (· + c τ)) (fun s => ∏ j, (X - C (α j s * β s))) := by
  intro hP F Ω _ _ _ _ _ l _ ι A w h n r r' μ hr hr' hμ he HT c α β h1 h2 O _ _ _ Bw hj
  obtain ⟨d1, j1, p1⟩ := h1 O Bw hj
  obtain ⟨d2, j2, p2⟩ := h2 O Bw hj
  have tw := GlobalTheory.TwistAbove.twist_above l _ _ (UpperTheory.V.Loc.tiedP l) F Ω _ O Bw n r r' μ he
  have d3 := tw.1 d1 d2
  refine ⟨d3, fun τ L' τ' hτ => tw.2.2.2 τ _ _ (j1 τ L' τ' hτ) (j2 τ L' τ' hτ), fun s => ?_⟩
  obtain ⟨T⟩ := UpperTheory.V.Loc.tiedP l
  have hdet : Matrix.GeneralLinearGroup.det.comp (GlobalTheory.TripleGal.rk1 μ) = μ := by
    ext g
    simp [GlobalTheory.TripleGal.rk1, Matrix.det_unique]
  have hr'e : r' = Formalism.MainNotions.SumRepresentations.At.twGL r (Matrix.GeneralLinearGroup.det.comp (GlobalTheory.TripleGal.rk1 μ)) := by
    rw [hdet, GlobalTheory.TwistBridgeDR.twGL_eq]
    exact MonoidHom.ext fun g => Units.ext (he g)
  have c1 := Units.continuous_val.comp hr
  have c3 := Units.continuous_val.comp hr'
  have c2 : Continuous fun g => ((GlobalTheory.TripleGal.rk1 μ g : GL (Fin 1) (Qbar l)) : Matrix (Fin 1) (Fin 1) (Qbar l)) := by
    refine continuous_matrix fun i j => ?_
    have : (fun g => ((GlobalTheory.TripleGal.rk1 μ g : GL (Fin 1) (Qbar l)) : Matrix (Fin 1) (Fin 1) (Qbar l)) i j) =
        fun g => (μ g : Qbar l) := by
      funext g
      fin_cases i; fin_cases j
      simp [GlobalTheory.TripleGal.rk1]
    rw [this]
    exact Units.continuous_val.comp hμ
  have q1 := hP.isPstAt T Bw r c1 d1
  have q2 := hP.isPstAt T Bw _ c2 d2
  have q3 := hP.isPstAt T Bw r' c3 d3
  rw [hr'e] at q3
  rw [hr'e, GlobalTheory.TwistParamAbove.wdAt_twist l _ _ ⟨T⟩ ι F Ω A w h O Bw hj n r _ c1 c2 q1 q2 q3]
  exact charPol_lpChar _ _ s _ _ (p1 s) (p2 s)

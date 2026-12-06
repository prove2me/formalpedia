-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.exists_mod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:25:00.316381+00:00
-- url     : https://prove2.me/submissions/a2283bfb-6c7c-4985-a83e-34e222eea0e9

import Definitions.hex_1b.hex_f9.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ParZero
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Definitions.hex_97.hex_7b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_PiInfUnitNe
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_KReal_comb_pos
import Theorems.hex_a1.hex_c4.Thm_PositivityTheory_KReal_lie_tw
import Theorems.hex_e1.hex_f7.Thm_PositivityTheory_KReal_nontrivial_of_pair
import Theorems.hex_7f.hex_16.Thm_PositivityTheory_KReal_pair_pos
import Theorems.hex_ae.hex_30.Thm_PositivityTheory_KReal_side_of
import Theorems.hex_31.hex_77.Thm_PositivityTheory_KReal_thAct_mk
import Theorems.hex_91.hex_4d.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_actsD_zero
import Theorems.hex_8c.hex_11.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_exists_act
import Theorems.hex_d0.hex_8d.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_hasExp_div
import Theorems.hex_1d.hex_94.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_incM_map
import Theorems.hex_3f.hex_84.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_ker_stable
import Theorems.hex_7c.hex_cd.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_sumL_eq
import Theorems.hex_a6.hex_c6.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_sumPl_single
import Theorems.hex_98.hex_33.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_tens_hw
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open FockH1Action (Mat Ix fockAct1 fockAct2 cPair)
open Formalism.BasicNotions.TH (upq Jm)
open PositivityTheory.KReal ReciprocityTheory.ChartRestriction.G.ThK.Real
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution (hD : Dic) {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om om'} {Rm : RealMaps F a a'}
    (hT : IsTriple B G X om om') (hR : IsRealMaps B G om om' Rm) {R S : ℕ} (eR : R + G.p + G.q = a + a') (eS : S = G.p + G.q)
    (C : InfinitePlace F → Matrix (Fin (a + a')) (Ix R S) ℂ)
    (hC : ∀ w, IsFrame (Complex.I • (incM F G.W.J).map (piInf (B.emb w))) (C w)) (hCθ : ∀ w, G.W.θ w * C w = C w * Jm R S) :
    ∃ (act : (InfinitePlace F → Mat R S) →ₗ[ℂ] Module.End ℂ Rm.Pi) (f₀ : Rm.Pi),
      HWMod act (fun w c => (lamW B (a - G.p) G.p R S w c : ℂ)) f₀ ∧
      ∀ γ ∈ Lines σ G.W, ∀ Y, IsGen B.emb C γ Y → ∀ f ∈ G.M.Pol B.ψ B.emb, ∃ f₁ : SInf F _,
        ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ ∧ Rm.p f₁ = act Y (Rm.p f) := by
  have par := hD.even_im_hermitian_sub F E σ B a a' G X om om' hT
  obtain ⟨hb, hg, hc, hw, -⟩ := hT
  have e1 := hg.eBig
  have e2 := hg.aBig
  obtain ⟨d2, hd2⟩ := hg.even
  choose A hA hAθ using fun w => hD.frame _ _ _ _ _ (hg.hV.sig w) (hg.hV.cartan w)
  have hA1 : ∀ w, IsFrame ((1 : ℂ) • (incM F G.V.J).map (piInf (B.emb w))) (A w) := fun w => by
    rw [incM_map, one_smul]; exact hA w
  have fr : Framed B.emb (incM F G.V.J) (incM F G.W.J) 1 Complex.I A C := ⟨one_mul _, hA1, hC⟩
  obtain ⟨Φ, hΦ⟩ := hD.fock F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co 1 Complex.I A C hb.cm hb.std fr
  have hr := hD.range F E σ _ _ _ _ _ _ G.V G.W G.M B.ψ B.emb A C Φ hb.cm hb.std fr hAθ hCθ hΦ
  have hwp : IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F G.V.J) (incM F G.W.J) G.M.co X.β (X.β / X.α) om := hw
  have hW2 := hD.snd F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co 1 Complex.I A C Φ _ X.β B.mβ hb.cm hb.std fr hΦ hwp.1 hc.expβ
  obtain ⟨d, hd, hB1⟩ := hwp.2.1
  have hW1 := hD.fst F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co d 1 Complex.I A C Φ _ _ _ hb.cm hb.std fr hΦ hd hB1
    (hasExp_div B.emb hc.expβ hc.expα)
  have mem : ∀ T, Φ T ∈ G.M.Pol B.ψ B.emb := fun T => hr ▸ LinearMap.mem_range_self Φ T
  let q := Rm.p ∘ₗ Φ
  have hq : Function.Surjective q := by
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, hr]; exact hR.quot.onto
  let aP := fun w : InfinitePlace F => twAct (a - G.p) G.p R S ((B.mβ w : ℂ) / 2)
  let a1 : InfinitePlace F → Mat (a - G.p) G.p →ₗ[ℂ] Module.End ℂ (FockH1Action.Pol (a - G.p) G.p R S) := fun w =>
    fockAct1 _ _ _ _ + ((((B.mβ w - B.mα w : ℤ) : ℂ) / 2) • Matrix.traceLinearMap _ ℂ ℂ).smulRight 1
  have s2 : ∀ γ ∈ Lines σ G.W, ∀ Y, IsGen B.emb C γ Y → ∀ T,
      ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) (Φ T) (Φ (sumL aP Y T)) := fun γ hγ Y hY T => by
    rw [sumL_eq]
    exact (hD.laws F _ (Φ T) _ (Φ T)).1 _ (fun t => map_zero _) (hW2 γ hγ Y hY T)
  have s1 : ∀ Y T, q (sumL a1 Y T) = 0 := fun Y T => by
    refine ker_stable (sumL a1) ⊤ (LinearMap.ker q) (fun Y hY T _ => ?_) Y T trivial
    obtain ⟨γ, hγ, hgen⟩ := hD.line F E σ _ _ _ B.emb _ 1 A hb.cm hA1 Y hY
    rw [sumL_eq]
    exact hR.quot.lie γ hγ _ (mem T) _ ((hD.laws F _ (Φ T) _ (Φ T)).1 _ (fun t => map_zero _) (hW1 γ hγ Y hgen T))
  obtain ⟨act, ha⟩ := exists_act (sumL aP) q hq (ker_stable _ _ _ fun Y hY T hT => by
    obtain ⟨γ, hγ, hgen⟩ := hD.line F E σ _ _ _ B.emb _ Complex.I C hb.cm hC Y hY
    exact (hR.lie γ hγ _ (mem T) 0 (zero_mem _) _ 0 (s2 γ hγ Y hgen T) (actsD_zero (κ' := Unit) om' _)
      (hT.trans (map_zero _).symm)).trans (map_zero _))
  have side : ∀ w, Side (lamW B (a - G.p) G.p R S w) (ThC (a - G.p) G.p R S ((((B.mα w - B.mβ w : ℤ) : ℚ) / 2 : ℚ) : ℂ))
      (thAct _ _ _ _ _ ((B.mβ w : ℂ) / 2)) := fun w => by
    obtain ⟨k, hk⟩ := par w
    have hκ := hg.kappa w
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - d2 + S by omega)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + d2 - S by omega)
    have hRq : (R : ℚ) + S = d2 + d2 := by exact_mod_cast (show R + S = d2 + d2 by omega)
    have hkq : ((B.mα w - B.mβ w : ℤ) : ℚ) / 2 = k := by rw [hk]; push_cast; ring
    have hn' : (k : ℚ) - d2 + S = n := by exact_mod_cast hn
    have hm' : (k : ℚ) + d2 - S = m := by exact_mod_cast hm
    have h1 : ((B.mα w - B.mβ w : ℤ) : ℚ) / 2 = n + cPair R S := by rw [hkq, cPair]; linarith
    have h2 : ((B.mα w - B.mβ w : ℤ) : ℚ) / 2 = m - cPair R S := by rw [hkq, cPair]; linarith
    have b1 : (G.p : ℚ) < ((a - G.p : ℕ) : ℚ) := by exact_mod_cast (show G.p < a - G.p by omega)
    have b2 : (((a - G.p : ℕ) : ℚ)) < m + G.p := by exact_mod_cast (show a - G.p < m + G.p by omega)
    have n0 : 0 < n := by omega
    have m0 : 0 < m := by omega
    have := side_of _ ((B.mβ w : ℂ) / 2) _ ((B.mβ w : ℚ) / 2) rfl (by push_cast; rfl) _
      (comb_pos (p := a - G.p) (q := G.p) (r := R) (s := S) (by omega) (by omega) n0 m0 _ _ h1 h2
        (by rw [cPair]; have : (0 : ℚ) ≤ n := by positivity
            linarith) (by rw [cPair]; linarith))
      (nontrivial_of_pair _ _ rfl (pair_pos (by omega) (by omega) n0 m0 _ h1 h2))
    convert this using 1
    funext c
    rcases c with c | c <;> simp only [lamW, laPos] <;> split_ifs <;> linarith
  obtain ⟨f₀, hf₀⟩ := tens_hw _ _ side aP (fun w => lie_tw _ _ _ _ _) (fun w => thMkC _ _ _ _ _)
    (fun w => Submodule.mkQ_surjective _) (fun w Y y => (thAct_mk _ _ _ _ _ _ Y y).symm) q hq
    (fun w y x hx => by
      have hx' := (Submodule.Quotient.mk_eq_zero _).1 hx
      refine (iSup_le ?_ : _ ≤ LinearMap.ker (q ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y w)) hx'
      rintro Z _ ⟨x, rfl⟩
      have := s1 (Pi.single w Z) (PiTensorProduct.tprod ℂ (Function.update y w x))
      rw [sumL_eq, sumPl_single, Function.update_idem, Function.update_self] at this
      refine Eq.trans ?_ this
      simp only [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
      congr 3
      simp only [a1, act1, chiTr, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        LinearMap.smulRight_apply, Matrix.traceLinearMap_apply, smul_eq_mul, sub_eq_add_neg, ← neg_smul]
      congr 2
      push_cast; ring)
    act (fun Y t => by rw [ha, sumL_eq])
  refine ⟨act, f₀, hf₀, fun γ hγ Y hY f hf => ?_⟩
  rw [← hr] at hf
  obtain ⟨T, rfl⟩ := hf
  exact ⟨_, s2 γ hγ Y hY T, (ha Y T).symm⟩

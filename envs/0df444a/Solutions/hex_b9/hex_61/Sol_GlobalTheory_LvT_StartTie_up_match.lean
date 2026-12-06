-- Prove2me | solution 1 for GlobalTheory.LvT.StartTie.up_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:31.035476+00:00
-- url     : https://prove2.me/submissions/4b089fab-5279-4ab8-8e0a-dcc0c3f15a34

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_97.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalDilatedClass
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Theorems.hex_d9.hex_4c.Thm_GlobalTheory_LvT_StartTie_valAt_smul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_01.hex_87.Thm_Formalism_L2_Col_Deco_up_congr
import Theorems.hex_e4.hex_25.Thm_GlobalTheory_Mem_Col2_DilFv_exists_act_equiv
import Theorems.hex_fb.hex_3a.Thm_GlobalTheory_Mem_Col2_DilFv_exists_red_equiv
import Theorems.hex_59.hex_26.Thm_GlobalTheory_Mem_Col2_DilFv_fv_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StartTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ)
variable {S}
variable {S' : GStep E K n} {ST : Finset (HeightOneSpectrum (𝓞 E))} {A : TDat S ST} {A' : TDat S' ST} {T : ℕ}
namespace GlobalTheory.LvT.StartTie
theorem _root_.solution (hf : S.Free) (hA : A.Ok T) (hT : A.Tied T) (hA' : A'.Ok T) (hT' : A'.Tied T) (P : ST)
    (s : ∀ c, Finset (A.lv P c)) (hs : ∀ c x, x ∈ s c ↔ A.fv P c x = 1)
    (c' : S'.Cl) (s' : Finset (A'.lv P c')) (hs' : ∀ x, x ∈ s' ↔ A'.fv P c' x = 1)
    (φ : S.Cl → Fr emb σ n → ℂ) (φ' : S'.Cl → Fr emb σ n → ℂ) (b : S.β) (d : S.D b)
    (hN : A.N b d = A'.N c'.1 (S'.rep c')) (hF : A.f b d P = A'.f c'.1 (S'.rep c') P)
    (hup : ∀ x ∈ A.N b d, A.f b d P x = 1 →
      valAt S' emb σ φ' c'.1 (A'.up c'.1 (S'.rep c') P x) = valAt S emb σ φ b (A.up b d P x)) :
    valAt S emb σ (fun c => ∑ x ∈ s c, valAt S emb σ φ c.1 (A.upPt P c x)) b d =
      ∑ x ∈ s', valAt S' emb σ φ' c'.1 (A'.upPt P c' x) := by
  have hmv := S.mv_smul b d
  obtain ⟨u, hu⟩ := DilFv.exists_act_equiv A hA b (S.mv b d) (S.rep (S.cl b d)) (A'.N c'.1 (S'.rep c'))
    (by rw [hmv]; exact hN)
  obtain ⟨e, he⟩ := DilFv.exists_red_equiv P.1.asIdeal u
  have hfv : ∀ x : A.N b (S.rep (S.cl b d)), A.f b d P (u x) = A.f b (S.rep (S.cl b d)) P x := fun x => by
    have := hA.f_act b (S.mv b d) (S.rep (S.cl b d)) P x
    rwa [hmv, ← hu] at this
  show S.tr emb σ b (S.mv b d) (∑ x ∈ s (S.cl b d), valAt S emb σ φ b (A.upPt P (S.cl b d) x)) = _
  rw [map_sum]
  refine Finset.sum_equiv e.toEquiv (fun x => ?_) fun x hx => ?_
  · rw [hs, hs']
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have e1 := DilFv.fv_mk A hA P (S.cl b d) x
    have e2 := DilFv.fv_mk A' hA' P c' (u x)
    have e3 : A'.fv P c' (e.toEquiv (Submodule.Quotient.mk x)) = A'.fv P c' (Submodule.Quotient.mk (u x)) :=
      congrArg _ (he x)
    rw [e1, e3, e2, ← hF, hfv]
  · have hx0 : (Submodule.Quotient.mk (Quotient.out x) : A.lv P (S.cl b d)) = x := Quotient.out_eq x
    have h1 : A.f b (S.rep (S.cl b d)) P (Quotient.out x : A.N b (S.rep (S.cl b d))) = 1 := by
      rw [← (hs _ x).1 hx]
      conv_rhs => rw [← hx0]
      exact (DilFv.fv_mk A hA P (S.cl b d) _).symm
    have h2 := hT.up_act b (S.mv b d) (S.rep (S.cl b d)) P _ (Quotient.out x : A.N b (S.rep (S.cl b d))).2 h1
    rw [hmv, ← hu] at h2
    have h3 : (Submodule.Quotient.mk (Quotient.out (e.toEquiv x)) : A'.lv P c') =
        Submodule.Quotient.mk (u (Quotient.out x)) :=
      (Quotient.out_eq _).trans ((congrArg e hx0).symm.trans (he _))
    rw [Submodule.Quotient.eq] at h3
    have h4 := Submodule.mem_map_of_mem (f := (A'.N c'.1 (S'.rep c')).subtype) h3
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at h4
    have h5 := hT'.up_congr c'.1 (S'.rep c') P _ _ h4
    unfold TDat.upPt
    rw [← valAt_smul emb σ hf]
    refine Eq.trans ?_ (congrArg _ h5.symm)
    rw [hup _ (by rw [hN]; exact (u _).2) ((hfv _).trans h1), h2]
end GlobalTheory.LvT.StartTie

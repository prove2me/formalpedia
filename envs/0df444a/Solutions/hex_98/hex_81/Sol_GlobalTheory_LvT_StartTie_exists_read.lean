-- Prove2me | solution 1 for GlobalTheory.LvT.StartTie.exists_read
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:26:05.549251+00:00
-- url     : https://prove2.me/submissions/4c5d1b60-6c3d-4f0f-a1d1-7db1b9739731

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_97.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalDilatedClass
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Theorems.hex_d7.hex_62.Thm_GlobalTheory_LvT_StartTie_exists_lift
import Theorems.hex_6a.hex_ac.Thm_GlobalTheory_LvT_StartTie_exists_pt
import Theorems.hex_d9.hex_4c.Thm_GlobalTheory_LvT_StartTie_valAt_smul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
attribute [local instance] GStep.finβ GStep.decβ GStep.grpG GStep.actD
namespace GStep
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
end GStep
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
attribute [local instance] GStep.finβ GStep.decβ GStep.grpG GStep.actD
namespace GStep
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
end GStep
end GlobalTheory.Mem.Col2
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
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StartTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
variable {X : Fields} {n : ℕ} {ST SG Q Q' : Finset (HeightOneSpectrum (𝓞 X.E))} {T : ℕ}
  {y y' : Ys X n} {β β' : Type} {iβ : Fintype β} {jβ : DecidableEq β} {iβ' : Fintype β'} {jβ' : DecidableEq β'}
  {Λ : β → LevFam X.E X.K n SG} {Θ : β → LevQFam X.E X.K n Q} {pref : DecoF X.E n ST SG Q → Prop}
  {Λ' : β' → LevFam X.E X.K n SG} {Θ' : β' → LevQFam X.E X.K n Q'} {pref' : DecoF X.E n ST SG Q' → Prop}
  (σ : X.K →+* ℂ) (lam : X.Tau → DomWeight n)
theorem solution (hy : ∀ N, y.ys N = {∅}) (b₀ : β) (hb : ∀ b, b = b₀) {Λ₀ : LevFam X.E X.K n SG} (hΛ : ∀ b, Λ b = Λ₀)
    (hΛ' : ∀ b, Λ' b = Λ₀) (hΘ : ∀ b, Θ b = LevQFam.top X.E X.K n Q) (hΘ' : ∀ b, Θ' b = LevQFam.top X.E X.K n Q')
    (hf : (stepY ST y β Λ Θ pref).Free) :
    ∃ e : ((stepY ST y β Λ Θ pref).Cl → Fr X.emb σ n → ℂ) →ₗ[ℂ] ((stepY ST y' β' Λ' Θ' pref').Cl → Fr X.emb σ n → ℂ),
      ∀ φ (b : β) (b' : β') (p : PtY ST SG Q y) (p' : PtY ST SG Q' y'), p.1.1.deco = p'.1.1.deco →
        valAt (stepY ST y' β' Λ' Θ' pref') X.emb σ (e φ) b' p' = valAt (stepY ST y β Λ Θ pref) X.emb σ φ b p := by
  choose π hπ using fun c : (stepY ST y' β' Λ' Θ' pref').Cl =>
    exists_pt (Q := Q) hy (show PtY ST SG Q' y' from (stepY ST y' β' Λ' Θ' pref').rep c).1.1.deco
  refine ⟨LinearMap.pi fun c => ((stepY ST y β Λ Θ pref).trTo X.emb σ b₀ (π c)).toLinearMap ∘ₗ
    LinearMap.proj ((stepY ST y β Λ Θ pref).cl b₀ (π c)), fun φ b b' p p' h => ?_⟩
  obtain rfl := hb b
  have hm := (stepY ST y' β' Λ' Θ' pref').mv_smul b' p'
  obtain ⟨g, g1, g2, g3⟩ := exists_lift hy ((hΛ b).trans (hΛ' b').symm) (hΘ b) (hΘ' b')
    ((stepY ST y' β' Λ' Θ' pref').mv b' p') (π ((stepY ST y' β' Λ' Θ' pref').cl b' p')) p _ (hπ _)
    (h.trans (congrArg (fun q : PtY ST SG Q' y' => q.1.1.deco) hm).symm)
  have h1 := valAt_smul X.emb σ hf φ b g (π ((stepY ST y' β' Λ' Θ' pref').cl b' p'))
  refine Eq.trans ?_ (h1.symm.trans (congrArg _ g1))
  have h2 : (stepY ST y' β' Λ' Θ' pref').tr X.emb σ b' ((stepY ST y' β' Λ' Θ' pref').mv b' p') =
      (stepY ST y β Λ Θ pref).tr X.emb σ b g :=
    congrArg₂ (trFr X.emb σ) (congrArg (ufGL X.E n) g2.symm) g3.symm
  exact congrFun (congrArg DFunLike.coe h2) _

-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.free_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:11:59.047161+00:00
-- url     : https://prove2.me/submissions/f2b6c958-e620-40a0-927a-e9d6d253906a

import Definitions.hex_45.hex_71.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_TopLengthBoundViaSplitting
import Definitions.hex_0a.hex_29.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_LemmaFiveThreeExtensionOfModule
import Definitions.hex_8f.hex_63.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CompositeOfChainHolds
import Theorems.hex_9a.hex_94.Thm_Formalism_NG_columnJ
import Theorems.hex_1e.hex_4c.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_top_length_bound_via_splitting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (X X' : Type)
    (T : Subalgebra O (X → O)) (T' : Subalgebra O (X' → O)) (Z : Set X) (p : X' → X) (q : ℕ)
    (b : Fin q → (X' → O)) (d : Type) [Fintype d] [DecidableEq d]
    (R' : Subalgebra O (X' → Matrix d d (FractionRing O))) [IsNoetherian R' R']
    (Tc : Type) [CommRing Tc] [Algebra Tc R'] [∀ x', Module Tc (EvalSp O d R' x')]
    [∀ x', IsScalarTower Tc R' (EvalSp O d R' x')]
    (G : Type) [Group G] (r : G →* R') (χ : G →* Tcˣ) (E e₁ : R') (δ : Tc)
    (π' : X') (ρπ : R' →ₐ[O] Matrix d d O) (t : ℕ) (ht : 1 ≤ t) (bl : d → Fin (t + 1))
    (ρk : ∀ k : Fin (t + 1), R' →ₐ[O] Matrix {a // bl a = k} {a // bl a = k} O)
    [∀ k, SMulCommClass R' O (blockRestrictedRepresentationType bl ρk k)] [∀ k, Module Tc (blockRestrictedRepresentationType bl ρk k)]
    [∀ k, IsScalarTower Tc R' (blockRestrictedRepresentationType bl ρk k)] [∀ k, IsScalarTower O R' (blockRestrictedRepresentationType bl ρk k)]
    (sE : Finset G) (tE : G → Tc) (δO : O)
    (hR : RingTop O X X' T T' p q b d R' Tc G r χ E e₁ δ π' ρπ t ht bl ρk sE tE δO)
    (hB : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (colIdx : ι → ℕ) (D : ℕ → Subgroup G) (j : ℕ → ℕ)
      (Kc : ∀ l, Fin (j (colIdx l)) → G → R') (k0 : ι → G → R'),
      (∀ x', p x' ∉ Z → ∃ φ : ColNNJ r χ E e₁ δ (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 →ₗ[R']
        EvalSp O d R' x', φ ≠ 0) →
      vcc T Z (p π') ≤ ∑ k : Fin (t + 1), Module.length O
        (ColNNJ r χ E e₁ δ (fun l => D (colIdx l)) (fun l => j (colIdx l)) Kc k0 →ₗ[R'] blockRestrictedRepresentationType bl ρk k)) :
    LocalToDisplayFree O X X' T Z p d R' Tc G r χ E e₁ δ π' t ht bl ρk δO := by
  obtain ⟨ha, hb, hc, hEE, hee, hpts, hρπ, hbl, hsurj, hblk, hcard1, hEsum, hE0, hδ0, hτ0, hne, hC,
    hOne⟩ := hR
  intro ι _ _ colIdx hinj D j e' Kc k0 hoff ℓ cB what₂ qs deg s vhE H0 Sha hk0
    cols eO vδ N h0 L _ _ _ tens v₁ κ HcG Hc F Vo VS Io IS ε T₁ T₂ _ _ _ _ ρ₁ ρ₂ inc π γ lam Cs _ _
    cls pr Fs Im cT I γQ ζ ζO nQ u hIn0 hInC hIn1
  refine top_length_bound_via_splitting O X X' T T' Z p q b ha (fun x _ => hb x) d R' hc Tc G r χ E e₁ δ ι colIdx hinj
    D j e' Kc k0 hEE hee ?_ π' ρπ hρπ t ht bl hbl ρk hsurj hblk ?_ hcard1
    sE tE δO ℓ cB what₂ qs deg s vhE H0 Sha hEsum hk0
    L tens v₁ κ HcG Hc F Vo VS Io IS ε T₁ T₂ ρ₁ ρ₂ inc π γ lam Cs cls pr Fs Im
    cT I γQ ζ ζO nQ u hE0 hδ0 hτ0 hne hIn0 ?_ ?_
  · intro x' hx'
    obtain ⟨δx, h1, h2, h3, h4⟩ := hpts x'
    exact ⟨δx, h1, h2, h3, h4, (hoff x' hx').1, (hoff x' hx').2⟩
  · refine hB ι colIdx D j Kc k0 fun x' hx' => ?_
    obtain ⟨δx, h1, h2, h3, h4⟩ := hpts x'
    exact columnJ R' Tc (FractionRing O) (EvalSp O d R' x') G r χ E e₁ δ ι (fun l => D (colIdx l))
      (fun l => j (colIdx l)) Kc k0 hEE hee δx h1 h2 h3 h4 (hoff x' hx').1 (hoff x' hx').2
  · intro c hc2
    obtain ⟨h1, h2, h3, h4⟩ := hC c hc2
    exact ⟨h1, h2, h3, h4, (hInC c hc2).1, (hInC c hc2).2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hOne
    exact ⟨h1, h2, h3, h4, hIn1⟩
end Formalism.RepresentationBoundsCohomology.ringDataObjects

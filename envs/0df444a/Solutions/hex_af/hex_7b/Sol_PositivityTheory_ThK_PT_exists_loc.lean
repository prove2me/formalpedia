-- Prove2me | solution 1 for PositivityTheory.ThK.PT.exists_loc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:28:19.015809+00:00
-- url     : https://prove2.me/submissions/d56f6394-8cd0-4dea-ba4c-e11d11ad1616

import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_48.hex_42.Thm_GlobalTheory_LFun_under_eq_of_isInertAt
import Theorems.hex_a4.hex_ba.Thm_PositivityTheory_ThK_PT_continuous_loc
import Theorems.hex_45.hex_a9.Thm_PositivityTheory_ThK_PT_loc_eq_one
import Theorems.hex_14.hex_fa.Thm_PositivityTheory_ThK_PT_psi_good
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
open PositivityTheory PositivityTheory.ThK
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open PositivityTheory.ThK.PT
attribute [local instance] GlobalTheory.LocalData.complRel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
attribute [local instance] PositivityTheory.ThK.PT.locField
attribute [local instance] PositivityTheory.ThK.PT.charZeroFv
attribute [local instance] PositivityTheory.ThK.PT.invTwoFv
attribute [local instance] PositivityTheory.ThK.PT.modTopEv
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {v : Pl F}
  {w : HeightOneSpectrum (𝓞 E)}
theorem solution (h1 : LocPairEx) (hT : IsTriple B G X om om') (hw : IsInertAt F E v w) (hv : v ∉ X.T) :
    ∃ ψv χ dv omv dv' omv', IsLocPair G.M B.ψ X.β (X.β / X.α) om v ψv dv χ 1 omv ∧
      IsLocPair G.M' B.ψ X.α (X.α / X.β) om' v ψv dv' χ 1 omv' ∧ Continuous ψv ∧ ψv ≠ 1 ∧ Continuous χ := by
  have P : PairOK B G.V G.W G.M om := ⟨hT.base, ⟨_, _, hT.geo.hV⟩, ⟨_, _, hT.geo.hW⟩, hT.geo.hM, _, _, hT.weil⟩
  have P' : PairOK B G.V' G.W G.M' om' := ⟨hT.base, ⟨_, _, hT.geo.hV'⟩, ⟨_, _, hT.geo.hW⟩, hT.geo.hM', _, _, hT.weil'⟩
  obtain ⟨ψv, dv, χ, χ₁, omv, L⟩ := h1 F E σ _ _ B _ _ _ _ _ _ P hT.weil v
  obtain ⟨ψv', dv', χ', χ₁', omv', L'⟩ := h1 F E σ _ _ B _ _ _ _ _ _ P' hT.weil' v
  obtain rfl : ψv' = ψv := AddChar.ext _ _ fun x => (L'.psi x).trans (L.psi x).symm
  have hab : w ∉ above E (X.T : Set (Pl F)) := fun h => hv (under_eq_of_isInertAt hw ▸ h)
  have uα := hT.chars.unrα w hab
  have uβ := hT.chars.unrβ w hab
  have hres : ∀ t, X.β (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) t) =
      X.α (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) t) := fun t => Circle.ext (by
    rw [hT.chars.resα t, hT.chars.resβ t, neg_one_pow_congr (Nat.even_add.1 hT.geo.even)])
  have k1 : ∀ {μ}, IsLocChar (X.β / X.α) v μ → μ = 1 := fun H =>
    loc_eq_one hw (div_eq_mul_inv X.β X.α ▸ uβ.mul uα.inv) (fun t => by rw [MonoidHom.div_apply, hres, div_self']) H
  have k2 : ∀ {μ}, IsLocChar (X.α / X.β) v μ → μ = 1 := fun H =>
    loc_eq_one hw (div_eq_mul_inv X.α X.β ▸ uα.mul uβ.inv) (fun t => by rw [MonoidHom.div_apply, hres, div_self']) H
  obtain rfl := k1 L.chW
  obtain rfl := k2 L'.chW
  obtain rfl : χ = χ' := div_eq_one.1 (k1 fun z hz => by rw [MonoidHom.div_apply, MonoidHom.div_apply, L.chX z hz, L'.chX z hz])
  obtain ⟨c1, c2⟩ := psi_good hT.base.std (hT.base.inert v w hw).2.2 L.psi
  exact ⟨_, _, dv, omv, dv', omv', L, L', c1, c2, continuous_loc hw hT.chars.heckeβ.1 L.chX⟩

-- Prove2me | solution 1 for GlobalTheory.PushTwistChi.eventually_isFiniteQC_and_chi_pushforward_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:48:38.784481+00:00
-- url     : https://prove2.me/submissions/05916183-6e51-4b01-880b-31baa1099978

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_ba.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePushforwardEulerCharTwist
import Theorems.hex_20.hex_8b.Thm_GlobalTheory_ProperFinite_eventually_subsingleton_cohOn
import Theorems.hex_53.hex_d0.Thm_GlobalTheory_ProperFinite_isFiniteQC_pushforward
import Theorems.hex_9a.hex_7b.Thm_GlobalTheory_ProperFinite_nonempty_coh_pushforward_equiv
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Twist_isFiniteQC_twist
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_d2.hex_65.Thm_GlobalTheory_exists_fin_affine_cover
import Theorems.hex_94.hex_1e.Thm_GlobalTheory_isAffineHom_diagonal_of_isSeparated
import Theorems.hex_a0.hex_b9.Thm_GlobalTheory_isAffineOpen_finset_biInf
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PushTwistChi
namespace GlobalTheory.PushTwistChi
theorem _root_.solution : ∀ (k : Type) [Field k] (T T' : Scheme.{0}) [Algebra k Γ(T, ⊤)] [Algebra k Γ(T', ⊤)], IsProjSurface k T → IsProjSurface k T' → ∀ (ρ : T' ⟶ T), ρ ≫ strHom k T = strHom k T' → ∀ (L : LB T'), IsAmpleLB L → ∀ (H : T'.Modules), QCoh.IsFiniteQC H → ∀ᶠ n in atTop, QCoh.IsFiniteQC ((Scheme.Modules.pushforward ρ).obj (twist H (lbPow L n))) ∧ chi k ((Scheme.Modules.pushforward ρ).obj (twist H (lbPow L n))) = chi k (twist H (lbPow L n)) := by
  intro k _ T T' _ _ hT hT' ρ hρ L hL H hH
  have hPT := (isProper_and_exists_isAmpleLB_of_isProjOver hT.isProjOver).1
  have hPT' := (isProper_and_exists_isAmpleLB_of_isProjOver hT'.isProjOver).1
  have : IsProper (ρ ≫ strHom k T) := hρ ▸ hPT'
  have : IsProper ρ := .of_comp ρ (strHom k T)
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (strHom k T)
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace (strHom k T)
  have := isAffineHom_diagonal_of_isSeparated (strHom k T)
  have hπ : ∀ r : k, ρ.appTop (algebraMap k Γ(T, ⊤) r) = algebraMap k Γ(T', ⊤) r := fun r => by
    rw [algebraMap_eq_strHom k T, algebraMap_eq_strHom k T', ← hρ, Scheme.Hom.comp_appTop]
    rfl
  obtain ⟨m, D, hD, hc⟩ := exists_fin_affine_cover (X := T) (V := ⊤) isCompact_univ
  have hD' := isAffineOpen_finset_biInf hD
  have hV : ∀ᶠ n : ℕ in atTop, ∀ I : Finset (Fin m), I.Nonempty → ∀ q, 0 < q →
      Subsingleton (cohOn (twist H (lbPow L n)) (ρ ⁻¹ᵁ (⨅ i ∈ I, D i)) q) :=
    eventually_all.2 fun I => eventually_all.2 fun hI =>
      GlobalTheory.ProperFinite.eventually_subsingleton_cohOn ρ hL H (hD' I hI)
  filter_upwards [hV] with n hn
  have := GlobalTheory.Twist.isFiniteQC_twist (F := H) (isLB_lbPow hL.isLB n)
  have hF := GlobalTheory.ProperFinite.isFiniteQC_pushforward ρ hL (twist H (lbPow L n))
  refine ⟨hF, chi_eq_of_linearEquiv k fun p => ?_⟩
  exact (GlobalTheory.ProperFinite.nonempty_coh_pushforward_equiv k ρ hπ _ hc hD' hn p).some
end GlobalTheory.PushTwistChi

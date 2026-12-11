-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.order_total_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:00.801746+00:00
-- url     : https://prove2.me/submissions/27870c78-ac6a-480e-bcd5-814c6bb4ce63

import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
import Definitions.hex_da.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreDef
import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
import Theorems.hex_50.hex_71.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWjRg_mul
import Theorems.hex_42.hex_17.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWjRg_pow
import Theorems.hex_0f.hex_f8.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWjRg_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O] {w : O}
  {g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')}
  {J : Type} [Fintype J] {A : J → Type} [∀ j, Fintype (A j)] {B : J → Type} [∀ j, Fintype (B j)] {M : Type} [Fintype M]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {sR : RHH O X} {dR : ℕ} (hR : InWjRg X.p X.n' O w 1 (hhLetters X.TT) g sR dR)
    {sC : ∀ j, A j → RHH O X} {dC : ∀ j, A j → ℕ} (hC : ∀ j a, InWjRg X.p X.n' O w 1 (hhLetters X.TT) g (sC j a) (dC j a))
    {sH : ∀ j, B j → RHH O X} {dH : ∀ j, B j → ℕ} (hH : ∀ j i, InWjRg X.p X.n' O w 1 (hhLetters X.TT) g (sH j i) (dH j i))
    {sM : M → RHH O X} {dM : M → ℕ} (hM : ∀ a, InWjRg X.p X.n' O w 1 (hhLetters X.TT) g (sM a) (dM a))
    (lv : ∀ j, B j → ℕ) (mult : M → ℕ) :
    InWjRg X.p X.n' O w 1 (hhLetters X.TT) g
      (sR * ((∏ j, ∏ a, sC j a) * ((∏ j, ∏ i, sH j i ^ lv j i) * ∏ a, sM a ^ mult a)))
      (dR + ((∑ j, ∑ a, dC j a) + ((∑ j, ∑ i, lv j i * dH j i) + ∑ a, mult a * dM a))) := by
  refine inWjRg_mul hR (inWjRg_mul ?_ (inWjRg_mul ?_ ?_))
  · exact inWjRg_prod Finset.univ (fun j => ∏ a, sC j a) (fun j => ∑ a, dC j a)
      (fun j _ => inWjRg_prod Finset.univ (sC j) (dC j) (fun a _ => hC j a))
  · exact inWjRg_prod Finset.univ (fun j => ∏ i, sH j i ^ lv j i) (fun j => ∑ i, lv j i * dH j i)
      (fun j _ => inWjRg_prod Finset.univ (fun i => sH j i ^ lv j i) (fun i => lv j i * dH j i)
        (fun i _ => inWjRg_pow (hH j i) (lv j i)))
  · exact inWjRg_prod Finset.univ (fun a => sM a ^ mult a) (fun a => mult a * dM a)
      (fun a _ => inWjRg_pow (hM a) (mult a))
end Formalism.MainNotions.ColumnSystems.Pf

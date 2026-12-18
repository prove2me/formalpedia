-- Prove2me | solution 1 for ProperEqExtensive.PPADRed.extract
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:20:22.053522+00:00
-- url     : https://prove2.me/submissions/5a011967-f45c-4105-8c81-1ff7c7622024

import Theorems.hex_81.hex_0b.Thm_ProperEqExtensive_PPADRed_ext_math
import Theorems.hex_ff.hex_f0.Thm_ProperEqExtensive_PPADRed_ext_poly

open ProperEqExtensive ProperEqExtensive.PPADRed

theorem solution :
    ∃ P' : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable P' ∧
      ∀ Γ : EFG, Γ.IsPolymatrix → ∀ (N : ℕ) (z : Fin N → ℚ),
        Γ.IsEpsSeqProperEqFloor (ppadEps Γ) (Γ.unflat (Circuit.extend fun k => (z k : ℝ))) →
        ∃ x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ,
          P' (pairCode Γ.enc (encRatVec z)) = Γ.encProfile x ∧ Γ.IsNFProperEqPoint (Γ.ofRat x) := by
  obtain ⟨P', hP', hspec⟩ := ext_poly
  refine ⟨P', hP', fun Γ hp N z hz => ?_⟩
  obtain ⟨hne, hb, hext⟩ := ext_math Γ hp N z hz
  obtain ⟨l, hl, hPl⟩ := hspec Γ N z hne hb
  exact ⟨Ext.extOut Γ l, hPl, hext l hl⟩

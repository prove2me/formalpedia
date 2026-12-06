-- Prove2me | solution 1 for Formalism.L2.G.Model.gen_A
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:41:39.623731+00:00
-- url     : https://prove2.me/submissions/ef89b5b2-c2d2-4dcd-9db2-33afc9db5807

import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Definitions.hex_86.hex_c1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MatQTwDet
import Definitions.hex_e6.hex_45.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_EdgeLatOfG
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LaTwTranspose
import Theorems.hex_18.hex_d9.Thm_Formalism_L2_G_Model_Aa_inv_mul
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_8d.hex_89.Thm_Formalism_L2_G_Model_inA_iff
import Theorems.hex_95.hex_bd.Thm_Formalism_L2_G_Model_key_iff
import Theorems.hex_75.hex_a1.Thm_Formalism_L2_G_Model_pol_iff
import Theorems.hex_ec.hex_61.Thm_Formalism_L2_G_Model_pol_of_map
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
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det)
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
  {S : Type} [Fintype S] [DecidableEq S]
theorem solution (h : HidaSetting p n' W Qq O Kf ι σ j w) (m : ℕ) (hm : 1 ≤ m) (vec : S → Bool) (d : S → ℕ)
    (hs : S → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hhs : ∀ x, IsUnit (hs x).det)
    (F : MvPolynomial (S × Fin (m + 1)) (KK O)) (hF : F ∈ Pol (KK O) (m + 1) d) :
    InA (O := O) F ↔
      thF h m vec hs F ∈ tensorLat O Kf (fun s => nablaLTw O Kf m (letterWt m (d s) (vec s)) (hs s)) := by
  have hF' := (pol_iff h _ _ _).1 hF
  have key := key_iff O Kf m hm vec d hs hs hhs 1 _ hF'
  simp only [Aa_inv_mul _ _ (hhs _), one_smul] at key
  rw [Lin_one] at key
  rw [inA_iff h]
  constructor
  · rintro ⟨P0, hP0⟩
    obtain ⟨y, hy, hxy⟩ := key.2 ⟨P0, pol_of_map h P0 (hP0 ▸ hF'), hP0⟩
    unfold thF
    rw [hxy]
    exact hy
  · intro hx
    obtain ⟨G, -, hG⟩ := key.1 ⟨_, hx, rfl⟩
    exact ⟨G, hG⟩

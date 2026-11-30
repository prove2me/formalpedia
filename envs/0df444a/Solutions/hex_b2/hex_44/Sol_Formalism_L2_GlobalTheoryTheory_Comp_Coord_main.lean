-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Comp.Coord.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:13:16.456104+00:00
-- url     : https://prove2.me/submissions/f9a7a01f-0e80-4e0f-a5b9-20de1f9316cb

import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
import Theorems.hex_ed.hex_7c.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Comp_Coord_Q__mul_Q_88e841ec4a41
import Theorems.hex_f2.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_mem_mapQ_lat
import Theorems.hex_59.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_Comp_mem_companion
import Theorems.hex_33.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_base_lattice_self_dual
import Theorems.hex_c4.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_companion
import Theorems.hex_1c.hex_f2.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_isLat_dl
import Theorems.hex_0c.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_isLat_lat
import Theorems.hex_7e.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_Comp_conjQ_mem
import Theorems.hex_28.hex_d2.Thm_Formalism_L2_GlobalTheoryTheory_Comp_det_conjQ
import Theorems.hex_63.hex_7c.Thm_Formalism_L2_GlobalTheoryTheory_Comp_glob_selfdual
import Theorems.hex_3a.hex_1b.Thm_Formalism_L2_GlobalTheoryTheory_Comp_isLat_glob
import Theorems.hex_92.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_Comp_mem_hat_map_glob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable {hc : CMData F E} {S : HSpace E} {N : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.Comp
namespace Coord
theorem _root_.solution (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E))
    (hco : ∀ x y, stdH E N (co x) (co y) = S.hT x y)
    {L : Submodule (𝓞 E) S.V} (hL : Submodule.IsLattice E L)
    {Λb : Submodule (𝓞 E) (n → E)} (hΛb : IsLat Λb) (g : GL n 𝒜)
    (hg : g ∈ UPts hc.sig K.J (FiniteAdeleRing (𝓞 F) F))
    (hyl : ∀ u : n → 𝒜, u ∈ hat F (K.lat L) ↔ ((g⁻¹ : GL n 𝒜) : Matrix n n 𝒜) *ᵥ u ∈ hat F Λb)
    {a : 𝓞 E} (ha : a ≠ 0) (hbase : Λb ⊔ Ideal.span {a} • dl hc.sig K.J Λb = K.lat S.L0) :
    ∃ Ln : SDLat E N,
      (∀ y, co y ∈ Ln.1 ↔ ∃ x ∈ L, ∃ b ∈ Formalism.HermitianLatticesTheory.dual S.hT L, y = x + (a : E) • b) ∧
      ∃ g' ∈ UstdAf hc N, Carries g' (K.StandardHermitianLattice co hco).1 Ln.1 ∧
        Matrix.GeneralLinearGroup.det g' = Matrix.GeneralLinearGroup.det g := by
  have hcomp := K.companion hL hΛb g hg hyl ha hbase
  have hL0 := K.isLat_lat S.standardTuple_isLattice
  refine ⟨⟨mapQ (K.Q co) (globLat g (K.lat S.L0)),
    K.isSDLat co hco (isLat_glob hL0 g) (glob_selfdual hc.sig K.J K.isLat_dl hL0 K.base_lattice_self_dual g hg)⟩, ?_,
    conjQ (K.Q co) (K.Q' co) (K.Q_mul_Q' co) (K.Q'_mul_Q co) g,
    conjQ_mem hc.sig K.J _ _ _ _ (K.hQ co hco) g hg, ?_, ?_⟩
  · intro y
    show co y ∈ mapQ (K.Q co) (globLat g (K.lat S.L0)) ↔ _
    rw [← hcomp, K.mem_mapQ_lat, mem_companion]
  · intro v
    exact mem_hat_map_glob (K.Q co) (K.Q' co) (K.Q_mul_Q' co) (K.Q'_mul_Q co) hL0 g v
  · ext
    exact det_conjQ (K.Q co) (K.Q' co) (K.Q_mul_Q' co) (K.Q'_mul_Q co) g
end Coord
end Formalism.L2.GlobalTheoryTheory.Comp

-- Prove2me | solution 1 for Formalism.L2.G.jP_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:26:47.344635+00:00
-- url     : https://prove2.me/submissions/470a6581-099d-4f80-be78-173834b275fc

import Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_21.hex_3f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP
import Theorems.hex_9f.hex_73.Thm_Formalism_L2_G_locGL_apply
import Theorems.hex_a9.hex_4d.Thm_Formalism_BasicNotions_Spaces_baseGram_isHermitian
import Theorems.hex_c4.hex_1d.Thm_Formalism_L2_G_bc_secAll_same


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV : ℕ} {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
namespace Formalism.L2.G
theorem _root_.solution (I : LocId L p nV W Qq) (hdet : IsUnit sp.gram0.det)
    (g : ∀ v : Fin nV, GL (Fin R.k) ((I.plc v).adicCompletion F)) (v : Fin nV) :
    bc ((RingHom.fst _ _).comp (I.spl (I.plc v) (I.pl v).2).toRingHom)
      (bc (prV (E := E) (I.plc v)) (jP I hdet g : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))) = g v := by
  show bc _ (bc (prV (E := E) (I.plc v)) (secAll F E sp.cm.sig sp.gram0 I.plc I.plc_inj _ : GL (Fin R.k) _)) = g v
  rw [bc_secAll_same]
  have := locGL_apply sp.cm.sig sp.gram0 sp.baseGram_isHermitian hdet _ (I.spl (I.plc v) (I.pl v).2)
    (I.spl_sig (I.plc v) (I.pl v).2) ((I.uGL hdet v).symm (g v))
  exact this.symm.trans ((I.uGL hdet v).apply_symm_apply (g v))
end Formalism.L2.G

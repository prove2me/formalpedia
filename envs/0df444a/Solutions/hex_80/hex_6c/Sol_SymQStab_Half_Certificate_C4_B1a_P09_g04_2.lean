-- Prove2me | solution 2 for SymQStab.Half.Certificate.C4_B1a_P09_g04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:44.768833+00:00
-- url     : https://prove2.me/submissions/fce4af75-eae1-4fac-92f5-144d4b40f1e1

import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data
theorem solution :
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16148937 16148937) (.lf 21343647 21343647)) (.spT (.lf 16145926 16145926) (.lf 21339668 21339668))) (.spC (.spT (.lf 26538357 26538357) (.lf 29019752 29121105)) (.spT (.lf 26533409 26533409) (.lf 29005589 29106942)))) (.spT (.spC (.spT (.lf 16143013 16143013) (.lf 21335818 21335818)) (.spT (.lf 16140199 16140199) (.lf 21332098 21332098))) (.spC (.spT (.lf 26528622 26528622) (.lf 29005589 29102873)) (.spT (.lf 26523997 26523997) (.lf 29005589 29102873))))) (.spC (.spT (.spC (.spT (.lf 16137483 16137483) (.lf 21328508 21328508)) (.spT (.lf 16134864 16134864) (.lf 21325048 21325048))) (.spC (.spT (.lf 26519534 26519534) (.lf 28991433 29088710)) (.spT (.lf 26515231 26515231) (.lf 28991433 29088710)))) (.spT (.spC (.spT (.lf 16132344 16132344) (.lf 21321717 21321717)) (.spT (.lf 16129922 16129922) (.lf 21318515 21318515))) (.spC (.spT (.lf 26511089 26511089) (.lf 28991433 29077076)) (.spT (.lf 26507108 26507108) (.lf 28991433 29077076)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16127597 16127597) (.lf 21315442 21315442)) (.spT (.lf 16125370 16125370) (.lf 21312498 21312498))) (.spC (.spT (.lf 26503287 26503287) (.lf 28991426 29065435)) (.spT (.lf 26499627 26499627) (.lf 28991426 29065435)))) (.spT (.spC (.spT (.lf 16123240 16123240) (.lf 21309684 21309684)) (.spT (.lf 16121207 16121207) (.lf 21306998 21306998))) (.spC (.spT (.lf 26496127 26496127) (.lf 28977277 29051279)) (.spT (.lf 26492788 26492788) (.lf 28977277 29051279))))) (.spC (.spT (.spC (.spT (.lf 16119272 16119272) (.lf 21304440 21304440)) (.spT (.lf 16117435 16117435) (.lf 21302011 21302011))) (.spC (.spT (.lf 26489608 26489608) (.lf 28977277 29039651)) (.spT (.lf 26486588 26486588) (.lf 28977277 29039651)))) (.spT (.spC (.spT (.lf 16115694 16115694) (.lf 21299711 21299711)) (.spT (.lf 16114051 16114051) (.lf 21297539 21297539))) (.spC (.spT (.lf 26483727 26483727) (.lf 28977277 29039651)) (.spT (.lf 26481027 26481027) (.lf 28977277 29039651))))))) = true) := by
  first | rfl | decide

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:49.557099+00:00
-- url     : https://prove2.me/submissions/50fc6156-f2e0-4372-872c-5f80e549908e

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0c_sub_69_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10229407 10229407) (.lf 12941382 12941382)) (.spT (.lf 10214257 10214257) (.lf 12927468 12927468))) (.spC (.spT (.lf 15653357 15653357) (.lf 16802755 17219319)) (.spT (.lf 15640679 15640679) (.lf 16786387 17202950)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_69_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10199173 10199173) (.lf 12913619 12913619)) (.spT (.lf 10184154 10184154) (.lf 12899834 12899834))) (.spC (.spT (.lf 15628065 15628065) (.lf 16778234 17194662)) (.spT (.lf 15615515 15615515) (.lf 16761897 17178325)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_69_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22428493 22428493) (.lf 27853680 27853680)) (.spT (.lf 22409440 22409440) (.lf 27839567 27839567))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_69_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10169201 10169201) (.lf 12886114 12886114)) (.spT (.lf 10154313 10154313) (.lf 12872458 12872458))) (.spC (.spT (.lf 15603027 15603027) (.lf 16751503 17167450)) (.spT (.lf 15590603 15590603) (.lf 16743324 17159270)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_69_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10139490 10139490) (.lf 12858866 12858866)) (.spT (.lf 10124731 10124731) (.lf 12845336 12845336))) (.spC (.spT (.lf 15578241 15578241) (.lf 16727013 17142825)) (.spT (.lf 15565941 15565941) (.lf 16718849 17134661)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_69_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22390630 22390630) (.lf 27825688 27825688)) (.spT (.lf 22372060 22372060) (.lf 27812041 27812041))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_69_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10110035 10110035) (.lf 12831869 12831869)) (.spT (.lf 10095403 10095403) (.lf 12818464 12818464))) (.spC (.spT (.lf 15553703 15553703) (.lf 16702494 17118441)) (.spT (.lf 15541526 15541526) (.lf 16694347 17110294)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_69_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10080833 10080833) (.lf 12805122 12805122)) (.spT (.lf 10066327 10066327) (.lf 12791840 12791840))) (.spC (.spT (.lf 15529410 15529410) (.lf 16678043 17093924)) (.spT (.lf 15517354 15517354) (.lf 16669904 17085784)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_69_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22353727 22353727) (.lf 27798623 27798623)) (.spT (.lf 22335627 22335627) (.lf 27785430 27785430))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_69_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10051882 10051882) (.lf 12778620 12778620)) (.spT (.lf 10037499 10037499) (.lf 12765461 12765461))) (.spC (.spT (.lf 15505358 15505358) (.lf 16660776 17077632)) (.spT (.lf 15493422 15493422) (.lf 16644537 17061394)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_69_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10023177 10023177) (.lf 12752361 12752361)) (.spT (.lf 10008916 10008916) (.lf 12739322 12739322))) (.spC (.spT (.lf 15481546 15481546) (.lf 16636477 17054556)) (.spT (.lf 15469728 15469728) (.lf 16620262 17038341)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_69_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22317759 22317759) (.lf 27772459 27772459)) (.spT (.lf 22300118 22300118) (.lf 27759709 27759709))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_69 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10229407 10229407) (.lf 12941382 12941382)) (.spT (.lf 10214257 10214257) (.lf 12927468 12927468))) (.spC (.spT (.lf 15653357 15653357) (.lf 16802755 17219319)) (.spT (.lf 15640679 15640679) (.lf 16786387 17202950)))) (.spT (.spC (.spT (.lf 10199173 10199173) (.lf 12913619 12913619)) (.spT (.lf 10184154 10184154) (.lf 12899834 12899834))) (.spC (.spT (.lf 15628065 15628065) (.lf 16778234 17194662)) (.spT (.lf 15615515 15615515) (.lf 16761897 17178325))))) (.spC (.spT (.lf 22428493 22428493) (.lf 27853680 27853680)) (.spT (.lf 22409440 22409440) (.lf 27839567 27839567)))) (.spT (.spC (.spT (.spC (.spT (.lf 10169201 10169201) (.lf 12886114 12886114)) (.spT (.lf 10154313 10154313) (.lf 12872458 12872458))) (.spC (.spT (.lf 15603027 15603027) (.lf 16751503 17167450)) (.spT (.lf 15590603 15590603) (.lf 16743324 17159270)))) (.spT (.spC (.spT (.lf 10139490 10139490) (.lf 12858866 12858866)) (.spT (.lf 10124731 10124731) (.lf 12845336 12845336))) (.spC (.spT (.lf 15578241 15578241) (.lf 16727013 17142825)) (.spT (.lf 15565941 15565941) (.lf 16718849 17134661))))) (.spC (.spT (.lf 22390630 22390630) (.lf 27825688 27825688)) (.spT (.lf 22372060 22372060) (.lf 27812041 27812041))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10110035 10110035) (.lf 12831869 12831869)) (.spT (.lf 10095403 10095403) (.lf 12818464 12818464))) (.spC (.spT (.lf 15553703 15553703) (.lf 16702494 17118441)) (.spT (.lf 15541526 15541526) (.lf 16694347 17110294)))) (.spT (.spC (.spT (.lf 10080833 10080833) (.lf 12805122 12805122)) (.spT (.lf 10066327 10066327) (.lf 12791840 12791840))) (.spC (.spT (.lf 15529410 15529410) (.lf 16678043 17093924)) (.spT (.lf 15517354 15517354) (.lf 16669904 17085784))))) (.spC (.spT (.lf 22353727 22353727) (.lf 27798623 27798623)) (.spT (.lf 22335627 22335627) (.lf 27785430 27785430)))) (.spT (.spC (.spT (.spC (.spT (.lf 10051882 10051882) (.lf 12778620 12778620)) (.spT (.lf 10037499 10037499) (.lf 12765461 12765461))) (.spC (.spT (.lf 15505358 15505358) (.lf 16660776 17077632)) (.spT (.lf 15493422 15493422) (.lf 16644537 17061394)))) (.spT (.spC (.spT (.lf 10023177 10023177) (.lf 12752361 12752361)) (.spT (.lf 10008916 10008916) (.lf 12739322 12739322))) (.spC (.spT (.lf 15481546 15481546) (.lf 16636477 17054556)) (.spT (.lf 15469728 15469728) (.lf 16620262 17038341))))) (.spC (.spT (.lf 22317759 22317759) (.lf 27772459 27772459)) (.spT (.lf 22300118 22300118) (.lf 27759709 27759709)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩) (by decide +kernel) c4_B0c_sub_69_p0 c4_B0c_sub_69_p1) c4_B0c_sub_69_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩) (by decide +kernel) c4_B0c_sub_69_p3 c4_B0c_sub_69_p4) c4_B0c_sub_69_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩) (by decide +kernel) c4_B0c_sub_69_p6 c4_B0c_sub_69_p7) c4_B0c_sub_69_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩) (by decide +kernel) c4_B0c_sub_69_p9 c4_B0c_sub_69_p10) c4_B0c_sub_69_p11)))

private theorem c4_B0c_sub_70_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9994716 9994716) (.lf 12726342 12726342)) (.spT (.lf 9980576 9980576) (.lf 12713422 12713422))) (.spC (.spT (.lf 15457969 15457969) (.lf 16612158 17028164)) (.spT (.lf 15446268 15446268) (.lf 16604067 17020073)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_70_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9966495 9966495) (.lf 12700560 12700560)) (.spT (.lf 9952474 9952474) (.lf 12687756 12687756))) (.spC (.spT (.lf 15434624 15434624) (.lf 16587883 17011832)) (.spT (.lf 15423038 15423038) (.lf 16579808 16995681)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_70_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22282702 22282702) (.lf 27747175 27747175)) (.spT (.lf 22265508 22265508) (.lf 27734855 27734855))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_70_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9938512 9938512) (.lf 12675011 12675011)) (.spT (.lf 9924609 9924609) (.lf 12662323 12662323))) (.spC (.spT (.lf 15411510 15411510) (.lf 16569364 16982439)) (.spT (.lf 15400038 15400038) (.lf 16561278 16974352)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_70_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9910764 9910764) (.lf 12649693 12649693)) (.spT (.lf 9896977 9896977) (.lf 12637120 12637120))) (.spC (.spT (.lf 15388622 15388622) (.lf 16545117 16959412)) (.spT (.lf 15377262 15377262) (.lf 16537042 16951337)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_70_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22248533 22248533) (.lf 27722746 27722746)) (.spT (.lf 22231774 22231774) (.lf 27710845 27710845))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_70_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9883248 9883248) (.lf 12624603 12624603)) (.spT (.lf 9869576 9869576) (.lf 12612143 12612143))) (.spC (.spT (.lf 15365958 15365958) (.lf 16528963 16943432)) (.spT (.lf 15354709 15354709) (.lf 16520900 16935369)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_70_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9855961 9855961) (.lf 12599738 12599738)) (.spT (.lf 9842402 9842402) (.lf 12587389 12587389))) (.spC (.spT (.lf 15343515 15343515) (.lf 16504751 16919113)) (.spT (.lf 15332376 15332376) (.lf 16496700 16911062)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_70_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22215229 22215229) (.lf 27699151 27699151)) (.spT (.lf 22198894 22198894) (.lf 27687659 27687659))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_70_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9828900 9828900) (.lf 12575095 12575095)) (.spT (.lf 9815453 9815453) (.lf 12562857 12562857))) (.spC (.spT (.lf 15321291 15321291) (.lf 16483365 16897852)) (.spT (.lf 15310260 15310260) (.lf 16475317 16889804)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_70_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9802062 9802062) (.lf 12550672 12550672)) (.spT (.lf 9788726 9788726) (.lf 12538542 12538542))) (.spC (.spT (.lf 15299283 15299283) (.lf 16467221 16880297)) (.spT (.lf 15288359 15288359) (.lf 16451148 16864224)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_70_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22182768 22182768) (.lf 27676368 27676368)) (.spT (.lf 22166847 22166847) (.lf 27665274 27665274))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_70 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9994716 9994716) (.lf 12726342 12726342)) (.spT (.lf 9980576 9980576) (.lf 12713422 12713422))) (.spC (.spT (.lf 15457969 15457969) (.lf 16612158 17028164)) (.spT (.lf 15446268 15446268) (.lf 16604067 17020073)))) (.spT (.spC (.spT (.lf 9966495 9966495) (.lf 12700560 12700560)) (.spT (.lf 9952474 9952474) (.lf 12687756 12687756))) (.spC (.spT (.lf 15434624 15434624) (.lf 16587883 17011832)) (.spT (.lf 15423038 15423038) (.lf 16579808 16995681))))) (.spC (.spT (.lf 22282702 22282702) (.lf 27747175 27747175)) (.spT (.lf 22265508 22265508) (.lf 27734855 27734855)))) (.spT (.spC (.spT (.spC (.spT (.lf 9938512 9938512) (.lf 12675011 12675011)) (.spT (.lf 9924609 9924609) (.lf 12662323 12662323))) (.spC (.spT (.lf 15411510 15411510) (.lf 16569364 16982439)) (.spT (.lf 15400038 15400038) (.lf 16561278 16974352)))) (.spT (.spC (.spT (.lf 9910764 9910764) (.lf 12649693 12649693)) (.spT (.lf 9896977 9896977) (.lf 12637120 12637120))) (.spC (.spT (.lf 15388622 15388622) (.lf 16545117 16959412)) (.spT (.lf 15377262 15377262) (.lf 16537042 16951337))))) (.spC (.spT (.lf 22248533 22248533) (.lf 27722746 27722746)) (.spT (.lf 22231774 22231774) (.lf 27710845 27710845))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9883248 9883248) (.lf 12624603 12624603)) (.spT (.lf 9869576 9869576) (.lf 12612143 12612143))) (.spC (.spT (.lf 15365958 15365958) (.lf 16528963 16943432)) (.spT (.lf 15354709 15354709) (.lf 16520900 16935369)))) (.spT (.spC (.spT (.lf 9855961 9855961) (.lf 12599738 12599738)) (.spT (.lf 9842402 9842402) (.lf 12587389 12587389))) (.spC (.spT (.lf 15343515 15343515) (.lf 16504751 16919113)) (.spT (.lf 15332376 15332376) (.lf 16496700 16911062))))) (.spC (.spT (.lf 22215229 22215229) (.lf 27699151 27699151)) (.spT (.lf 22198894 22198894) (.lf 27687659 27687659)))) (.spT (.spC (.spT (.spC (.spT (.lf 9828900 9828900) (.lf 12575095 12575095)) (.spT (.lf 9815453 9815453) (.lf 12562857 12562857))) (.spC (.spT (.lf 15321291 15321291) (.lf 16483365 16897852)) (.spT (.lf 15310260 15310260) (.lf 16475317 16889804)))) (.spT (.spC (.spT (.lf 9802062 9802062) (.lf 12550672 12550672)) (.spT (.lf 9788726 9788726) (.lf 12538542 12538542))) (.spC (.spT (.lf 15299283 15299283) (.lf 16467221 16880297)) (.spT (.lf 15288359 15288359) (.lf 16451148 16864224))))) (.spC (.spT (.lf 22182768 22182768) (.lf 27676368 27676368)) (.spT (.lf 22166847 22166847) (.lf 27665274 27665274)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩) (by decide +kernel) c4_B0c_sub_70_p0 c4_B0c_sub_70_p1) c4_B0c_sub_70_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩) (by decide +kernel) c4_B0c_sub_70_p3 c4_B0c_sub_70_p4) c4_B0c_sub_70_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩) (by decide +kernel) c4_B0c_sub_70_p6 c4_B0c_sub_70_p7) c4_B0c_sub_70_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩) (by decide +kernel) c4_B0c_sub_70_p9 c4_B0c_sub_70_p10) c4_B0c_sub_70_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10229407 10229407) (.lf 12941382 12941382)) (.spT (.lf 10214257 10214257) (.lf 12927468 12927468))) (.spC (.spT (.lf 15653357 15653357) (.lf 16802755 17219319)) (.spT (.lf 15640679 15640679) (.lf 16786387 17202950)))) (.spT (.spC (.spT (.lf 10199173 10199173) (.lf 12913619 12913619)) (.spT (.lf 10184154 10184154) (.lf 12899834 12899834))) (.spC (.spT (.lf 15628065 15628065) (.lf 16778234 17194662)) (.spT (.lf 15615515 15615515) (.lf 16761897 17178325))))) (.spC (.spT (.lf 22428493 22428493) (.lf 27853680 27853680)) (.spT (.lf 22409440 22409440) (.lf 27839567 27839567)))) (.spT (.spC (.spT (.spC (.spT (.lf 10169201 10169201) (.lf 12886114 12886114)) (.spT (.lf 10154313 10154313) (.lf 12872458 12872458))) (.spC (.spT (.lf 15603027 15603027) (.lf 16751503 17167450)) (.spT (.lf 15590603 15590603) (.lf 16743324 17159270)))) (.spT (.spC (.spT (.lf 10139490 10139490) (.lf 12858866 12858866)) (.spT (.lf 10124731 10124731) (.lf 12845336 12845336))) (.spC (.spT (.lf 15578241 15578241) (.lf 16727013 17142825)) (.spT (.lf 15565941 15565941) (.lf 16718849 17134661))))) (.spC (.spT (.lf 22390630 22390630) (.lf 27825688 27825688)) (.spT (.lf 22372060 22372060) (.lf 27812041 27812041))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10110035 10110035) (.lf 12831869 12831869)) (.spT (.lf 10095403 10095403) (.lf 12818464 12818464))) (.spC (.spT (.lf 15553703 15553703) (.lf 16702494 17118441)) (.spT (.lf 15541526 15541526) (.lf 16694347 17110294)))) (.spT (.spC (.spT (.lf 10080833 10080833) (.lf 12805122 12805122)) (.spT (.lf 10066327 10066327) (.lf 12791840 12791840))) (.spC (.spT (.lf 15529410 15529410) (.lf 16678043 17093924)) (.spT (.lf 15517354 15517354) (.lf 16669904 17085784))))) (.spC (.spT (.lf 22353727 22353727) (.lf 27798623 27798623)) (.spT (.lf 22335627 22335627) (.lf 27785430 27785430)))) (.spT (.spC (.spT (.spC (.spT (.lf 10051882 10051882) (.lf 12778620 12778620)) (.spT (.lf 10037499 10037499) (.lf 12765461 12765461))) (.spC (.spT (.lf 15505358 15505358) (.lf 16660776 17077632)) (.spT (.lf 15493422 15493422) (.lf 16644537 17061394)))) (.spT (.spC (.spT (.lf 10023177 10023177) (.lf 12752361 12752361)) (.spT (.lf 10008916 10008916) (.lf 12739322 12739322))) (.spC (.spT (.lf 15481546 15481546) (.lf 16636477 17054556)) (.spT (.lf 15469728 15469728) (.lf 16620262 17038341))))) (.spC (.spT (.lf 22317759 22317759) (.lf 27772459 27772459)) (.spT (.lf 22300118 22300118) (.lf 27759709 27759709)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9994716 9994716) (.lf 12726342 12726342)) (.spT (.lf 9980576 9980576) (.lf 12713422 12713422))) (.spC (.spT (.lf 15457969 15457969) (.lf 16612158 17028164)) (.spT (.lf 15446268 15446268) (.lf 16604067 17020073)))) (.spT (.spC (.spT (.lf 9966495 9966495) (.lf 12700560 12700560)) (.spT (.lf 9952474 9952474) (.lf 12687756 12687756))) (.spC (.spT (.lf 15434624 15434624) (.lf 16587883 17011832)) (.spT (.lf 15423038 15423038) (.lf 16579808 16995681))))) (.spC (.spT (.lf 22282702 22282702) (.lf 27747175 27747175)) (.spT (.lf 22265508 22265508) (.lf 27734855 27734855)))) (.spT (.spC (.spT (.spC (.spT (.lf 9938512 9938512) (.lf 12675011 12675011)) (.spT (.lf 9924609 9924609) (.lf 12662323 12662323))) (.spC (.spT (.lf 15411510 15411510) (.lf 16569364 16982439)) (.spT (.lf 15400038 15400038) (.lf 16561278 16974352)))) (.spT (.spC (.spT (.lf 9910764 9910764) (.lf 12649693 12649693)) (.spT (.lf 9896977 9896977) (.lf 12637120 12637120))) (.spC (.spT (.lf 15388622 15388622) (.lf 16545117 16959412)) (.spT (.lf 15377262 15377262) (.lf 16537042 16951337))))) (.spC (.spT (.lf 22248533 22248533) (.lf 27722746 27722746)) (.spT (.lf 22231774 22231774) (.lf 27710845 27710845))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9883248 9883248) (.lf 12624603 12624603)) (.spT (.lf 9869576 9869576) (.lf 12612143 12612143))) (.spC (.spT (.lf 15365958 15365958) (.lf 16528963 16943432)) (.spT (.lf 15354709 15354709) (.lf 16520900 16935369)))) (.spT (.spC (.spT (.lf 9855961 9855961) (.lf 12599738 12599738)) (.spT (.lf 9842402 9842402) (.lf 12587389 12587389))) (.spC (.spT (.lf 15343515 15343515) (.lf 16504751 16919113)) (.spT (.lf 15332376 15332376) (.lf 16496700 16911062))))) (.spC (.spT (.lf 22215229 22215229) (.lf 27699151 27699151)) (.spT (.lf 22198894 22198894) (.lf 27687659 27687659)))) (.spT (.spC (.spT (.spC (.spT (.lf 9828900 9828900) (.lf 12575095 12575095)) (.spT (.lf 9815453 9815453) (.lf 12562857 12562857))) (.spC (.spT (.lf 15321291 15321291) (.lf 16483365 16897852)) (.spT (.lf 15310260 15310260) (.lf 16475317 16889804)))) (.spT (.spC (.spT (.lf 9802062 9802062) (.lf 12550672 12550672)) (.spT (.lf 9788726 9788726) (.lf 12538542 12538542))) (.spC (.spT (.lf 15299283 15299283) (.lf 16467221 16880297)) (.spT (.lf 15288359 15288359) (.lf 16451148 16864224))))) (.spC (.spT (.lf 22182768 22182768) (.lf 27676368 27676368)) (.spT (.lf 22166847 22166847) (.lf 27665274 27665274)))))) = true) :=
  ⟨c4_B0c_sub_69, c4_B0c_sub_70⟩

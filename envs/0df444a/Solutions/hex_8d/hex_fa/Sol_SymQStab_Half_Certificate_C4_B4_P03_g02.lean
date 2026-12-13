-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:52:07.169059+00:00
-- url     : https://prove2.me/submissions/afae4e74-1cf9-4206-b33d-52599b7fc171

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_70_p0 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17150427 17150427) (.lf 17589004 21181047)) (.spT (.lf 15154702 18198158) (.lf 17554768 21146810))) (.lf 27345381 32916978)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p1 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15064033 18160594) (.lf 17529057 21104928)) (.spT (.lf 15117757 18120752) (.lf 17511972 21062216))) (.lf 27292024 32817960)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p2 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15027371 18094336) (.lf 17486395 21031504)) (.spT (.lf 15005390 18056003) (.lf 17460817 20988875))) (.lf 27238875 32730252)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p3 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14983424 18021004) (.lf 17435257 20949583)) (.spT (.lf 14961486 17991255) (.lf 17409729 20915546))) (.lf 27185726 32642522)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p4 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14932278 17953038) (.lf 17375742 20871620)) (.spT (.lf 14917696 17921952) (.lf 17358773 20837683))) (.lf 27106157 32549340)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p5 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14903142 17894217) (.lf 17341838 20807103)) (.spT (.lf 14874034 17857567) (.lf 17307967 20764765))) (.lf 27053267 32548747)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p6 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14859537 17821425) (.lf 17291098 20725789)) (.spT (.lf 14830486 17793298) (.lf 17257293 20691984))) (.lf 27000480 32461424)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p7 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14814089 17759929) (.lf 17238212 20655410)) (.spT (.lf 14732393 17661907) (.lf 17221427 20621840))) (.lf 27034168 32385100)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p8 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14737213 17662449) (.lf 17187820 20583036)) (.spT (.lf 14689312 17589878) (.lf 17171068 20541155))) (.lf 26981411 32298212)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p9 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14667801 17569743) (.lf 17145923 20516698)) (.spT (.lf 14646347 17532254) (.lf 17120844 20474899))) (.lf 26928764 32200656)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p10 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14624906 17500250) (.lf 17095780 20438587)) (.spT (.lf 14603493 17479522) (.lf 17070750 20413557))) (.lf 26876220 32124777)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p11 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14586812 17446733) (.lf 17051250 20377416)) (.spT (.lf 14572636 17416439) (.lf 17034679 20344275))) (.lf 26909478 32049047)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p12 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14544201 17385988) (.lf 17001441 20308110)) (.spT (.lf 14530053 17355753) (.lf 16984902 20275034))) (.lf 26856970 31973505)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p13 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14508790 17326895) (.lf 16960046 20241903)) (.spT (.lf 14494662 17296705) (.lf 16943532 20208875))) (.lf 26817667 31890227)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p14 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14414379 17263555) (.lf 16926978 20172879)) (.spT (.lf 14400344 17233424) (.lf 16910496 20139915))) (.lf 26765379 31814973)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_70_p15 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14379260 17203843) (.lf 16885736 20106079)) (.spT (.lf 14358238 17183399) (.lf 16861050 20081392))) (.lf 26726191 31753237)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_70 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17150427 17150427) (.lf 17589004 21181047)) (.spT (.lf 15154702 18198158) (.lf 17554768 21146810))) (.lf 27345381 32916978)) (.spT (.spC (.spT (.lf 15064033 18160594) (.lf 17529057 21104928)) (.spT (.lf 15117757 18120752) (.lf 17511972 21062216))) (.lf 27292024 32817960))) (.spC (.spT (.spC (.spT (.lf 15027371 18094336) (.lf 17486395 21031504)) (.spT (.lf 15005390 18056003) (.lf 17460817 20988875))) (.lf 27238875 32730252)) (.spT (.spC (.spT (.lf 14983424 18021004) (.lf 17435257 20949583)) (.spT (.lf 14961486 17991255) (.lf 17409729 20915546))) (.lf 27185726 32642522)))) (.spC (.spC (.spT (.spC (.spT (.lf 14932278 17953038) (.lf 17375742 20871620)) (.spT (.lf 14917696 17921952) (.lf 17358773 20837683))) (.lf 27106157 32549340)) (.spT (.spC (.spT (.lf 14903142 17894217) (.lf 17341838 20807103)) (.spT (.lf 14874034 17857567) (.lf 17307967 20764765))) (.lf 27053267 32548747))) (.spC (.spT (.spC (.spT (.lf 14859537 17821425) (.lf 17291098 20725789)) (.spT (.lf 14830486 17793298) (.lf 17257293 20691984))) (.lf 27000480 32461424)) (.spT (.spC (.spT (.lf 14814089 17759929) (.lf 17238212 20655410)) (.spT (.lf 14732393 17661907) (.lf 17221427 20621840))) (.lf 27034168 32385100))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14737213 17662449) (.lf 17187820 20583036)) (.spT (.lf 14689312 17589878) (.lf 17171068 20541155))) (.lf 26981411 32298212)) (.spT (.spC (.spT (.lf 14667801 17569743) (.lf 17145923 20516698)) (.spT (.lf 14646347 17532254) (.lf 17120844 20474899))) (.lf 26928764 32200656))) (.spC (.spT (.spC (.spT (.lf 14624906 17500250) (.lf 17095780 20438587)) (.spT (.lf 14603493 17479522) (.lf 17070750 20413557))) (.lf 26876220 32124777)) (.spT (.spC (.spT (.lf 14586812 17446733) (.lf 17051250 20377416)) (.spT (.lf 14572636 17416439) (.lf 17034679 20344275))) (.lf 26909478 32049047)))) (.spC (.spC (.spT (.spC (.spT (.lf 14544201 17385988) (.lf 17001441 20308110)) (.spT (.lf 14530053 17355753) (.lf 16984902 20275034))) (.lf 26856970 31973505)) (.spT (.spC (.spT (.lf 14508790 17326895) (.lf 16960046 20241903)) (.spT (.lf 14494662 17296705) (.lf 16943532 20208875))) (.lf 26817667 31890227))) (.spC (.spT (.spC (.spT (.lf 14414379 17263555) (.lf 16926978 20172879)) (.spT (.lf 14400344 17233424) (.lf 16910496 20139915))) (.lf 26765379 31814973)) (.spT (.spC (.spT (.lf 14379260 17203843) (.lf 16885736 20106079)) (.spT (.lf 14358238 17183399) (.lf 16861050 20081392))) (.lf 26726191 31753237)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B4_sub_70_p0 c4_B4_sub_70_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B4_sub_70_p2 c4_B4_sub_70_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B4_sub_70_p4 c4_B4_sub_70_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B4_sub_70_p6 c4_B4_sub_70_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B4_sub_70_p8 c4_B4_sub_70_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B4_sub_70_p10 c4_B4_sub_70_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B4_sub_70_p12 c4_B4_sub_70_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B4_sub_70_p14 c4_B4_sub_70_p15))))

private theorem c4_B4_sub_71_p0 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14348077 17145382) (.lf 16849117 20041324)) (.spT (.lf 14320108 17126394) (.lf 16816273 20016691))) (.lf 26668231 31833085)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p1 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14299141 17100152) (.lf 16791652 19986217)) (.spT (.lf 14285177 17070174) (.lf 16775254 19953421))) (.lf 26629185 31760714)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p2 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14271240 17037307) (.lf 16758888 19917741)) (.spT (.lf 14257304 17007388) (.lf 16742522 19885009))) (.lf 26577226 31685629)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p3 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14236439 16858744) (.lf 16718020 19862764)) (.spT (.lf 14215575 16830479) (.lf 16693519 19830095))) (.lf 26525368 31621219)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p4 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14201652 16800283) (.lf 16677169 19796962)) (.spT (.lf 14187756 16778738) (.lf 16660851 19772484))) (.lf 26499388 31467667)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p5 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14173941 16759654) (.lf 16644628 19750485)) (.spT (.lf 14146203 16716648) (.lf 16612055 19701626))) (.lf 26447682 31477300)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p6 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14139370 16690398) (.lf 16604031 19673934)) (.spT (.lf 14125522 16677057) (.lf 16587769 19657672))) (.lf 26409016 31416130)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p7 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14104840 16643208) (.lf 16563482 19619459)) (.spT (.lf 14091012 16613648) (.lf 16547243 19586981))) (.lf 26370349 31344462)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p8 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14077128 16661980) (.lf 16530939 19567809)) (.spT (.lf 14063327 16632415) (.lf 16514732 19535395))) (.lf 26318539 31269775)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p9 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14040380 16609063) (.lf 16487786 19507306)) (.spT (.lf 13969147 16521941) (.lf 16479731 19483142))) (.lf 26292862 31222184)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p10 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13948678 16491077) (.lf 16455583 19447939)) (.spT (.lf 13928235 16471294) (.lf 16431466 19423823))) (.lf 26325081 31147975)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p11 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13921461 16445199) (.lf 16423474 19396292)) (.spT (.lf 13907852 16424002) (.lf 16407420 19372210))) (.lf 26286556 31087233)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p12 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13887575 16400997) (.lf 16383499 19344907)) (.spT (.lf 13873987 16371816) (.lf 16367468 19312846))) (.lf 26331559 31026819)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p13 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13857613 16353095) (.lf 16348151 19290654)) (.spT (.lf 13844106 16324091) (.lf 16332217 19258786))) (.lf 26305845 30969043)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p14 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13823866 16308910) (.lf 16308340 19239315)) (.spT (.lf 13817123 16278519) (.lf 16300384 19207494))) (.lf 26267386 30908586)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_71_p15 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13803626 16256394) (.lf 16284462 19182508)) (.spT (.lf 13776692 16238272) (.lf 16252688 19158677))) (.lf 26228927 30858524)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_71 :
    evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14348077 17145382) (.lf 16849117 20041324)) (.spT (.lf 14320108 17126394) (.lf 16816273 20016691))) (.lf 26668231 31833085)) (.spT (.spC (.spT (.lf 14299141 17100152) (.lf 16791652 19986217)) (.spT (.lf 14285177 17070174) (.lf 16775254 19953421))) (.lf 26629185 31760714))) (.spC (.spT (.spC (.spT (.lf 14271240 17037307) (.lf 16758888 19917741)) (.spT (.lf 14257304 17007388) (.lf 16742522 19885009))) (.lf 26577226 31685629)) (.spT (.spC (.spT (.lf 14236439 16858744) (.lf 16718020 19862764)) (.spT (.lf 14215575 16830479) (.lf 16693519 19830095))) (.lf 26525368 31621219)))) (.spC (.spC (.spT (.spC (.spT (.lf 14201652 16800283) (.lf 16677169 19796962)) (.spT (.lf 14187756 16778738) (.lf 16660851 19772484))) (.lf 26499388 31467667)) (.spT (.spC (.spT (.lf 14173941 16759654) (.lf 16644628 19750485)) (.spT (.lf 14146203 16716648) (.lf 16612055 19701626))) (.lf 26447682 31477300))) (.spC (.spT (.spC (.spT (.lf 14139370 16690398) (.lf 16604031 19673934)) (.spT (.lf 14125522 16677057) (.lf 16587769 19657672))) (.lf 26409016 31416130)) (.spT (.spC (.spT (.lf 14104840 16643208) (.lf 16563482 19619459)) (.spT (.lf 14091012 16613648) (.lf 16547243 19586981))) (.lf 26370349 31344462))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14077128 16661980) (.lf 16530939 19567809)) (.spT (.lf 14063327 16632415) (.lf 16514732 19535395))) (.lf 26318539 31269775)) (.spT (.spC (.spT (.lf 14040380 16609063) (.lf 16487786 19507306)) (.spT (.lf 13969147 16521941) (.lf 16479731 19483142))) (.lf 26292862 31222184))) (.spC (.spT (.spC (.spT (.lf 13948678 16491077) (.lf 16455583 19447939)) (.spT (.lf 13928235 16471294) (.lf 16431466 19423823))) (.lf 26325081 31147975)) (.spT (.spC (.spT (.lf 13921461 16445199) (.lf 16423474 19396292)) (.spT (.lf 13907852 16424002) (.lf 16407420 19372210))) (.lf 26286556 31087233)))) (.spC (.spC (.spT (.spC (.spT (.lf 13887575 16400997) (.lf 16383499 19344907)) (.spT (.lf 13873987 16371816) (.lf 16367468 19312846))) (.lf 26331559 31026819)) (.spT (.spC (.spT (.lf 13857613 16353095) (.lf 16348151 19290654)) (.spT (.lf 13844106 16324091) (.lf 16332217 19258786))) (.lf 26305845 30969043))) (.spC (.spT (.spC (.spT (.lf 13823866 16308910) (.lf 16308340 19239315)) (.spT (.lf 13817123 16278519) (.lf 16300384 19207494))) (.lf 26267386 30908586)) (.spT (.spC (.spT (.lf 13803626 16256394) (.lf 16284462 19182508)) (.spT (.lf 13776692 16238272) (.lf 16252688 19158677))) (.lf 26228927 30858524)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B4_sub_71_p0 c4_B4_sub_71_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B4_sub_71_p2 c4_B4_sub_71_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B4_sub_71_p4 c4_B4_sub_71_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B4_sub_71_p6 c4_B4_sub_71_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B4_sub_71_p8 c4_B4_sub_71_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B4_sub_71_p10 c4_B4_sub_71_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B4_sub_71_p12 c4_B4_sub_71_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B4_sub_71_p14 c4_B4_sub_71_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17150427 17150427) (.lf 17589004 21181047)) (.spT (.lf 15154702 18198158) (.lf 17554768 21146810))) (.lf 27345381 32916978)) (.spT (.spC (.spT (.lf 15064033 18160594) (.lf 17529057 21104928)) (.spT (.lf 15117757 18120752) (.lf 17511972 21062216))) (.lf 27292024 32817960))) (.spC (.spT (.spC (.spT (.lf 15027371 18094336) (.lf 17486395 21031504)) (.spT (.lf 15005390 18056003) (.lf 17460817 20988875))) (.lf 27238875 32730252)) (.spT (.spC (.spT (.lf 14983424 18021004) (.lf 17435257 20949583)) (.spT (.lf 14961486 17991255) (.lf 17409729 20915546))) (.lf 27185726 32642522)))) (.spC (.spC (.spT (.spC (.spT (.lf 14932278 17953038) (.lf 17375742 20871620)) (.spT (.lf 14917696 17921952) (.lf 17358773 20837683))) (.lf 27106157 32549340)) (.spT (.spC (.spT (.lf 14903142 17894217) (.lf 17341838 20807103)) (.spT (.lf 14874034 17857567) (.lf 17307967 20764765))) (.lf 27053267 32548747))) (.spC (.spT (.spC (.spT (.lf 14859537 17821425) (.lf 17291098 20725789)) (.spT (.lf 14830486 17793298) (.lf 17257293 20691984))) (.lf 27000480 32461424)) (.spT (.spC (.spT (.lf 14814089 17759929) (.lf 17238212 20655410)) (.spT (.lf 14732393 17661907) (.lf 17221427 20621840))) (.lf 27034168 32385100))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14737213 17662449) (.lf 17187820 20583036)) (.spT (.lf 14689312 17589878) (.lf 17171068 20541155))) (.lf 26981411 32298212)) (.spT (.spC (.spT (.lf 14667801 17569743) (.lf 17145923 20516698)) (.spT (.lf 14646347 17532254) (.lf 17120844 20474899))) (.lf 26928764 32200656))) (.spC (.spT (.spC (.spT (.lf 14624906 17500250) (.lf 17095780 20438587)) (.spT (.lf 14603493 17479522) (.lf 17070750 20413557))) (.lf 26876220 32124777)) (.spT (.spC (.spT (.lf 14586812 17446733) (.lf 17051250 20377416)) (.spT (.lf 14572636 17416439) (.lf 17034679 20344275))) (.lf 26909478 32049047)))) (.spC (.spC (.spT (.spC (.spT (.lf 14544201 17385988) (.lf 17001441 20308110)) (.spT (.lf 14530053 17355753) (.lf 16984902 20275034))) (.lf 26856970 31973505)) (.spT (.spC (.spT (.lf 14508790 17326895) (.lf 16960046 20241903)) (.spT (.lf 14494662 17296705) (.lf 16943532 20208875))) (.lf 26817667 31890227))) (.spC (.spT (.spC (.spT (.lf 14414379 17263555) (.lf 16926978 20172879)) (.spT (.lf 14400344 17233424) (.lf 16910496 20139915))) (.lf 26765379 31814973)) (.spT (.spC (.spT (.lf 14379260 17203843) (.lf 16885736 20106079)) (.spT (.lf 14358238 17183399) (.lf 16861050 20081392))) (.lf 26726191 31753237)))))) = true) ∧
    (evalC4Tree fn4_B4_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14348077 17145382) (.lf 16849117 20041324)) (.spT (.lf 14320108 17126394) (.lf 16816273 20016691))) (.lf 26668231 31833085)) (.spT (.spC (.spT (.lf 14299141 17100152) (.lf 16791652 19986217)) (.spT (.lf 14285177 17070174) (.lf 16775254 19953421))) (.lf 26629185 31760714))) (.spC (.spT (.spC (.spT (.lf 14271240 17037307) (.lf 16758888 19917741)) (.spT (.lf 14257304 17007388) (.lf 16742522 19885009))) (.lf 26577226 31685629)) (.spT (.spC (.spT (.lf 14236439 16858744) (.lf 16718020 19862764)) (.spT (.lf 14215575 16830479) (.lf 16693519 19830095))) (.lf 26525368 31621219)))) (.spC (.spC (.spT (.spC (.spT (.lf 14201652 16800283) (.lf 16677169 19796962)) (.spT (.lf 14187756 16778738) (.lf 16660851 19772484))) (.lf 26499388 31467667)) (.spT (.spC (.spT (.lf 14173941 16759654) (.lf 16644628 19750485)) (.spT (.lf 14146203 16716648) (.lf 16612055 19701626))) (.lf 26447682 31477300))) (.spC (.spT (.spC (.spT (.lf 14139370 16690398) (.lf 16604031 19673934)) (.spT (.lf 14125522 16677057) (.lf 16587769 19657672))) (.lf 26409016 31416130)) (.spT (.spC (.spT (.lf 14104840 16643208) (.lf 16563482 19619459)) (.spT (.lf 14091012 16613648) (.lf 16547243 19586981))) (.lf 26370349 31344462))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14077128 16661980) (.lf 16530939 19567809)) (.spT (.lf 14063327 16632415) (.lf 16514732 19535395))) (.lf 26318539 31269775)) (.spT (.spC (.spT (.lf 14040380 16609063) (.lf 16487786 19507306)) (.spT (.lf 13969147 16521941) (.lf 16479731 19483142))) (.lf 26292862 31222184))) (.spC (.spT (.spC (.spT (.lf 13948678 16491077) (.lf 16455583 19447939)) (.spT (.lf 13928235 16471294) (.lf 16431466 19423823))) (.lf 26325081 31147975)) (.spT (.spC (.spT (.lf 13921461 16445199) (.lf 16423474 19396292)) (.spT (.lf 13907852 16424002) (.lf 16407420 19372210))) (.lf 26286556 31087233)))) (.spC (.spC (.spT (.spC (.spT (.lf 13887575 16400997) (.lf 16383499 19344907)) (.spT (.lf 13873987 16371816) (.lf 16367468 19312846))) (.lf 26331559 31026819)) (.spT (.spC (.spT (.lf 13857613 16353095) (.lf 16348151 19290654)) (.spT (.lf 13844106 16324091) (.lf 16332217 19258786))) (.lf 26305845 30969043))) (.spC (.spT (.spC (.spT (.lf 13823866 16308910) (.lf 16308340 19239315)) (.spT (.lf 13817123 16278519) (.lf 16300384 19207494))) (.lf 26267386 30908586)) (.spT (.spC (.spT (.lf 13803626 16256394) (.lf 16284462 19182508)) (.spT (.lf 13776692 16238272) (.lf 16252688 19158677))) (.lf 26228927 30858524)))))) = true) :=
  ⟨c4_B4_sub_70, c4_B4_sub_71⟩
